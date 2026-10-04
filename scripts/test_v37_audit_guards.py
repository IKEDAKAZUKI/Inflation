"""Execute failure-path mutations for every complete fixed audit generation."""
import unittest
from check_axioms import BEGIN,END
from v30_audit import V30_BEGIN,V30_END
from v31_audit import V31_BEGIN,V31_END
from v32_audit import V32_BEGIN,V32_END
from v33_audit import V33_BEGIN,V33_END
from v34_audit import V34_BEGIN,V34_END
from v35_audit import V35_BEGIN,V35_END
from v36_audit import V36_BEGIN,V36_END
from v37_audit import V37_BEGIN,V37_END,validate_combined
SETS=tuple({n+'.target'} for n in ['Old','V30','V31','V32','V33','V34','V35','V36','V37'])
MARKERS=((BEGIN,END),(V30_BEGIN,V30_END),(V31_BEGIN,V31_END),(V32_BEGIN,V32_END),
 (V33_BEGIN,V33_END),(V34_BEGIN,V34_END),(V35_BEGIN,V35_END),(V36_BEGIN,V36_END),(V37_BEGIN,V37_END))
BLOCKS=[a+"\n'"+next(iter(s))+"' depends on axioms: [propext, Classical.choice, Quot.sound]\n"+b+'\n' for (a,b),s in zip(MARKERS,SETS)]
GOOD=''.join(BLOCKS)
class AuditGuards(unittest.TestCase):
    def test_complete_nine_generations(self):self.assertEqual(validate_combined(GOOD,*SETS),(1,)*9)
    def test_no_axiom_dependencies(self):self.assertEqual(validate_combined(GOOD.replace('depends on axioms: [propext, Classical.choice, Quot.sound]','does not depend on any axioms'),*SETS),(1,)*9)
    def test_missing_fixed_generation(self):
        with self.assertRaises(ValueError):validate_combined(GOOD,*SETS[:-1])
    def test_empty_fixed_set(self):
        with self.assertRaises(ValueError):validate_combined(GOOD,*SETS[:-1],set())
    def test_overlapping_fixed_sets(self):
        with self.assertRaises(ValueError):validate_combined(GOOD,*SETS[:-1],SETS[0])
cases={'old_only':''.join(BLOCKS[:8]),'new_only':BLOCKS[-1],'reversed':''.join(reversed(BLOCKS))}
for a,b in MARKERS:
    for m in (a,b):
        cases['missing_'+m]=GOOD.replace(m,'')
        cases['duplicate_'+m]=GOOD.replace(m,m+'\n'+m)
        cases['truncated_'+m]=GOOD[:GOOD.index(m)]
for g,s in enumerate(SETS):
    name=next(iter(s));line="'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
    cases[f'missing_target_{g}']=GOOD.replace(line,'')
    cases[f'duplicate_target_{g}']=GOOD.replace(line,line+'\n'+line)
    cases[f'unknown_target_{g}']=GOOD.replace(name,'Unknown.target')
for ax in ('sorryAx','Lean.ofReduceBool','assumedQSIUnitary','assumedOutputCovariance'):
    cases['unapproved_'+ax]=GOOD.replace('[propext, Classical.choice, Quot.sound]',f'[{ax}]',1)
for i in range(8):
    perm=BLOCKS.copy();perm[i],perm[i+1]=perm[i+1],perm[i];cases[f'swap_{i}']=''.join(perm)
for i in range(10):
    pos=len(''.join(BLOCKS[:i]));cases[f'error_{i}']=GOOD[:pos]+'error: omitted proof\n'+GOOD[pos:]
for name,text in cases.items():
    def test(self,text=text):
        with self.assertRaises(ValueError):validate_combined(text,*SETS)
    setattr(AuditGuards,'test_reject_'+name,test)
if __name__=='__main__':unittest.main()
