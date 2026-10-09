#!/usr/bin/env python3
"""Additive mutation tests for four complete, ordered kernel-audit generations."""
import unittest
from check_axioms import BEGIN, END, validate_source
from v30_audit import V30_BEGIN, V30_END
from v31_audit import V31_BEGIN, V31_END
from v32_audit import V32_BEGIN, V32_END, validate_combined, normalize_v32

SETS = ({'Old.target'}, {'V30.target'}, {'V31.target'}, {'V32.target'})
MARKERS = ((BEGIN,END),(V30_BEGIN,V30_END),(V31_BEGIN,V31_END),(V32_BEGIN,V32_END))
BLOCKS = [a+"\n'"+next(iter(s))+"' depends on axioms: [propext, Classical.choice, Quot.sound]\n"+b+'\n'
          for (a,b),s in zip(MARKERS,SETS)]
GOOD = ''.join(BLOCKS)

class AuditGuards(unittest.TestCase):
    def test_complete_four_generation_passes(self):
        self.assertEqual(validate_combined(GOOD,*SETS),(1,1,1,1))
    def test_no_axioms_line_passes(self):
        text=GOOD.replace('depends on axioms: [propext, Classical.choice, Quot.sound]',
                          'does not depend on any axioms')
        self.assertEqual(validate_combined(text,*SETS),(1,1,1,1))

cases={
    'old_v30_success': ''.join(BLOCKS[:2]),
    'old_v31_success': ''.join(BLOCKS[:3]),
    'new_only_success': BLOCKS[3],
    'reversed_blocks': ''.join(reversed(BLOCKS)),
    'v31_v32_swapped': BLOCKS[0]+BLOCKS[1]+BLOCKS[3]+BLOCKS[2],
    'v30_v31_swapped': BLOCKS[0]+BLOCKS[2]+BLOCKS[1]+BLOCKS[3],
}
for a,b in MARKERS:
    for marker in (a,b):
        cases['missing_'+marker]=GOOD.replace(marker,'')
        cases['duplicated_'+marker]=GOOD.replace(marker,marker+'\n'+marker)
        cases['truncated_at_'+marker]=GOOD[:GOOD.index(marker)]
for g,s in enumerate(SETS):
    name=next(iter(s)); line="'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
    cases[f'missing_target_{g}']=GOOD.replace(line,'')
    cases[f'duplicate_target_{g}']=GOOD.replace(line,line+'\n'+line)
    cases[f'unknown_target_{g}']=GOOD.replace(name,'Unexpected.target')
for ax in ('sorryAx','Lean.ofReduceBool','unprovedGaussianExistence','PPTImpliesEB'):
    cases['unapproved_'+ax]=GOOD.replace('[propext, Classical.choice, Quot.sound]',f'[{ax}]',1)
for pos in (0,len(BLOCKS[0]),len(BLOCKS[0]+BLOCKS[1]),len(GOOD)):
    for err in ('error: broken proof\n','declaration uses `sorry`\n','panic: missing proof\n'):
        cases[f'error_{pos}_{err[:5]}']=GOOD[:pos]+err+GOOD[pos:]
for name,text in cases.items():
    def test(self,text=text):
        with self.assertRaises(ValueError): validate_combined(text,*SETS)
    setattr(AuditGuards,'test_reject_'+name.replace('.','_'),test)

if __name__=='__main__': unittest.main()
