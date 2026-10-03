#!/usr/bin/env python3
"""Additive mutation tests for every mandatory audit generation."""
import unittest
from check_axioms import BEGIN,END
from v30_audit import V30_BEGIN,V30_END
from v31_audit import V31_BEGIN,V31_END
from v32_audit import V32_BEGIN,V32_END
from v33_audit import V33_BEGIN,V33_END
from v34_audit import V34_BEGIN,V34_END
from v35_audit import V35_BEGIN,V35_END,validate_combined
SETS=({'Old.target'},{'V30.target'},{'V31.target'},{'V32.target'},{'V33.target'},{'V34.target'},{'V35.target'})
MARKERS=((BEGIN,END),(V30_BEGIN,V30_END),(V31_BEGIN,V31_END),(V32_BEGIN,V32_END),(V33_BEGIN,V33_END),(V34_BEGIN,V34_END),(V35_BEGIN,V35_END))
BLOCKS=[a+"\n'"+next(iter(s))+"' depends on axioms: [propext, Classical.choice, Quot.sound]\n"+b+'\n' for (a,b),s in zip(MARKERS,SETS)]
GOOD=''.join(BLOCKS)
class AuditGuards(unittest.TestCase):
    def test_complete_seven_generations(self): self.assertEqual(validate_combined(GOOD,*SETS),(1,1,1,1,1,1,1))
    def test_no_axiom_dependencies(self):
        self.assertEqual(validate_combined(GOOD.replace('depends on axioms: [propext, Classical.choice, Quot.sound]','does not depend on any axioms'),*SETS),(1,1,1,1,1,1,1))
cases={'old_v34_only':''.join(BLOCKS[:6]),'new_only':BLOCKS[-1],'reversed':''.join(reversed(BLOCKS))}
for a,b in MARKERS:
    for marker in (a,b):
        cases['missing_'+marker]=GOOD.replace(marker,'')
        cases['duplicate_'+marker]=GOOD.replace(marker,marker+'\n'+marker)
        cases['truncated_'+marker]=GOOD[:GOOD.index(marker)]
for g,s in enumerate(SETS):
    name=next(iter(s));line="'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
    cases[f'missing_target_{g}']=GOOD.replace(line,'')
    cases[f'duplicate_target_{g}']=GOOD.replace(line,line+'\n'+line)
    cases[f'unknown_target_{g}']=GOOD.replace(name,'Unknown.target')
for ax in ('sorryAx','Lean.ofReduceBool','unprovedGaussianImplementer','assumedOutputCovariance'):
    cases['unapproved_'+ax]=GOOD.replace('[propext, Classical.choice, Quot.sound]',f'[{ax}]',1)
for i in range(6):
    perm=BLOCKS.copy();perm[i],perm[i+1]=perm[i+1],perm[i]
    cases[f'swap_{i}']=''.join(perm)
for i in range(8):
    pos=len(''.join(BLOCKS[:i]))
    cases[f'error_{i}']=GOOD[:pos]+'error: omitted proof\n'+GOOD[pos:]
for name,text in cases.items():
    def test(self,text=text):
        with self.assertRaises(ValueError):validate_combined(text,*SETS)
    setattr(AuditGuards,'test_reject_'+name,test)
if __name__=='__main__':unittest.main()
