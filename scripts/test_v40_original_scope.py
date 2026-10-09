"""Regression tests for literal original claims and complete additive guard selection."""
from pathlib import Path
import json,shutil,tempfile,unittest
from v40_original_scope import SPECS,validate_literals
from v40_guard_suites import suites,suite_args
ROOT=Path(__file__).resolve().parents[1]
PROOF='Mukanov/Bosonic/AllRankGaussianZero.lean'

class OriginalScope(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v40-scope-')
        self.root=Path(self.temp.name)
        for name in [*SPECS,PROOF]:
            p=self.root/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/name,p)
    def tearDown(self):self.temp.cleanup()
    def test_original_statements_present(self):
        self.assertEqual(validate_literals(self.root),sum(map(len,SPECS.values())))
    def test_nonpositive_boundary_cannot_be_removed(self):
        p=self.root/'Mukanov/Paper/ReviewV40Spec.lean'
        p.write_text(p.read_text().replace('Matrix.det data.X ≤ 0','Matrix.det data.X < 0'))
        with self.assertRaises(ValueError):validate_literals(self.root)
    def test_original_output_cannot_be_replaced_by_matrix_label(self):
        p=self.root/'Mukanov/Paper/ReviewV40OperationalSpec.lean'
        p.write_text(p.read_text().replace('C.sourceTMSVOutputPT','aDeclaredMatrixPT'))
        with self.assertRaises(ValueError):validate_literals(self.root)
    def test_reference_cannot_be_restricted_to_nat(self):
        p=self.root/'Mukanov/Paper/ReviewV40Spec.lean'
        p.write_text(p.read_text().replace('(κ : Type) (T : FockTraceClass (ℕ × κ))','(T : FockTraceClass (ℕ × ℕ))'))
        with self.assertRaises(ValueError):validate_literals(self.root)
    def test_zero_input_energy_cannot_be_added(self):
        p=self.root/'Mukanov/Paper/ReviewV40OperationalSpec.lean'
        p.write_text(p.read_text().replace('(hn : 0 < n)','(hn : 0 ≤ n)'))
        with self.assertRaises(ValueError):validate_literals(self.root)

for path,contracts in SPECS.items():
    for name,clauses in contracts.items():
        def test(self,path=path,name=name,clause=clauses[0]):
            p=self.root/path;text=p.read_text();start=text.index('def '+name);end=text.index('\ntheorem ',start)
            section=text[start:end]
            if clause not in section:
                # Whitespace normalization is intentionally accepted by the validator.
                import re
                needle=re.sub(r'\s+','',clause);flat=re.sub(r'\s+','',section)
                self.assertIn(needle,flat)
                pattern=r'\s*'.join(re.escape(c) for c in needle)
                section,count=re.subn(pattern,'ALTERED_ORIGINAL_CLAUSE',section,count=1)
                self.assertEqual(count,1)
            else:section=section.replace(clause,'ALTERED_ORIGINAL_CLAUSE',1)
            p.write_text(text[:start]+section+text[end:])
            with self.assertRaises(ValueError):validate_literals(self.root)
        setattr(OriginalScope,'test_no_weakening_'+name,test)
for token in ['gaussian_threshold_of_regularizations','D.tensor_positive','actual_regular_gaussian_moment_law','channel_source_positive_pt_threshold']:
    def test(self,token=token):
        p=self.root/PROOF;p.write_text(p.read_text().replace(token,'missing_step'))
        with self.assertRaises(ValueError):validate_literals(self.root)
    setattr(OriginalScope,'test_required_'+token.replace('.','_'),test)

class GuardInventory(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v40-inventory-');self.root=Path(self.temp.name)
        self.manifest=json.loads((ROOT/'paper/REVIEW_V40_GUARD_SUITES.json').read_text())
        for name in self.manifest['all']:
            p=self.root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text('# inventory fixture\n')
        p=self.root/'paper/REVIEW_V40_GUARD_SUITES.json';p.parent.mkdir(parents=True);p.write_text(json.dumps(self.manifest))
    def tearDown(self):self.temp.cleanup()
    def test_all_original_and_new_selected(self):
        self.assertEqual(suites(self.root),self.manifest['all'])
        self.assertEqual(len(suite_args(self.root)),82)
    def test_missing_old_rejected(self):
        (self.root/self.manifest['preserved'][0]).unlink()
        with self.assertRaises(ValueError):suites(self.root)
    def test_missing_new_rejected(self):
        (self.root/self.manifest['additional'][0]).unlink()
        with self.assertRaises(ValueError):suites(self.root)
    def test_unregistered_old_glob_test_rejected(self):
        (self.root/'scripts/test_unregistered_guards.py').write_text('# unexpected\n')
        with self.assertRaises(ValueError):suites(self.root)
    def test_duplicate_selection_rejected(self):
        p=self.root/'paper/REVIEW_V40_GUARD_SUITES.json';d=self.manifest;d['all'].append(d['all'][0]);p.write_text(json.dumps(d))
        with self.assertRaises(ValueError):suites(self.root)
    def test_omitted_additional_selection_rejected(self):
        p=self.root/'paper/REVIEW_V40_GUARD_SUITES.json';d=self.manifest;d['all']=d['preserved'];p.write_text(json.dumps(d))
        with self.assertRaises(ValueError):suites(self.root)

if __name__=='__main__':unittest.main()
