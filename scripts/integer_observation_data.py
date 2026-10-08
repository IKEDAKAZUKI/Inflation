#!/usr/bin/env python3
"""Reproduce exact window declarations. Kernel arithmetic establishes acceptance."""
from pathlib import Path
from fractions import Fraction as Q
import json,argparse
DATA='paper/certificates/v47/observation-windows.json'
FOLDER='Mukanov/FiniteTurn/ObservationInteger'
CUTS=[Q(-575,2048),Q(-1149,4096),Q(4075,4096),Q(1019,1024)]
def rat(x):
    x=Q(x);return f'({x.numerator}/{x.denominator}:ℚ)'
def load(root):
    data=json.loads((root/DATA).read_text());rows=data['windows']
    if data['observation_domain']!='Icc (finiteN originalFiniteTurn.epsilon 20) 6' or data['initial_x']!='250':
        raise ValueError('Original physical domain or initialization changed')
    if data['parent_commit']!='b4d9c967b7ec9c33d25ddd44ff5f3361438d4550':raise ValueError('Wrong predecessor')
    if len(rows)!=149 or data['generator_output_is_proof'] is not False:raise ValueError('Invalid acceptance description')
    current=Q(-3)
    for r in rows:
        if set(r)!={'cell','lo','hi','zone'} or not isinstance(r['cell'],int) or not 473<=r['cell']<=617:
            raise ValueError('Wrong source cell')
        a,b=Q(r['lo']),Q(r['hi'])
        if a!=current or not a<b:raise ValueError('Gap, overlap, or invalid observation window')
        if b<=CUTS[0]:zone='before'
        elif CUTS[0]<=a and b<=CUTS[1]:zone='firstRoot'
        elif CUTS[1]<=a and b<=CUTS[2]:zone='between'
        elif CUTS[2]<=a and b<=CUTS[3]:zone='secondRoot'
        elif CUTS[3]<=a:zone='after'
        else:raise ValueError('A window crosses a certified root boundary')
        if r['zone']!=zone:raise ValueError('Wrong original sign region')
        current=b
    if current!=6:raise ValueError('Original final time omitted')
    return rows

def render(b,rows):
    part=rows[6*b:6*b+6]
    lines=['import Mukanov.Bosonic.IntegerObservationWindows']
    if b>=6:lines.append(f'import Mukanov.FiniteTurn.ObservationInteger.Batch{b-6:02d}')
    lines+=['','set_option autoImplicit false','set_option maxRecDepth 200000','set_option maxHeartbeats 100000000','namespace Mukanov.Bosonic','']
    names=[]
    for k,r in enumerate(part,6*b):
        n=f'integerObservationWindow{k:04d}';names.append(n)
        lines += [f'def {n} : ObservationWindow :=',f'  ⟨⟨{r["cell"]},by decide⟩,⟨{rat(r["lo"])},{rat(r["hi"])}⟩,.{r["zone"]}⟩',
            f'theorem integer_observation_window_{k:04d}_valid : IntegerObservation.Valid {n} := by decide +kernel','']
    lines += [f'def integerObservationWindowsBatch{b:02d} : List ObservationWindow := ['+','.join(names)+']',
        f'theorem integer_observation_windows_batch{b:02d}_valid : ∀ w ∈ integerObservationWindowsBatch{b:02d},IntegerObservation.Valid w := by',
        '  intro w hw',f'  simp only [integerObservationWindowsBatch{b:02d},List.mem_cons,List.not_mem_nil,or_false] at hw',
        '  rcases hw with '+' | '.join('rfl' for _ in names)]
    lines += [f'  · exact integer_observation_window_{k:04d}_valid' for k in range(6*b,6*b+len(part))]
    lines += ['',f'theorem integer_observation_windows_batch{b:02d}_chain :',
        f'    ObservationChain {rat(part[0]["lo"])} {rat(part[-1]["hi"])} integerObservationWindowsBatch{b:02d} := by decide +kernel',
        '', 'end Mukanov.Bosonic','']
    return '\n'.join(lines)

def check(root):
    rows=load(root)
    for b in range(25):
        p=root/FOLDER/f'Batch{b:02d}.lean'
        if not p.is_file() or p.is_symlink() or p.read_text()!=render(b,rows):
            raise ValueError('Original integer acceptance source changed: '+str(p))
    return {'windows':149,'batches':25,'integer_bits':128,'all_real_times_covered_by_chain':True,
        'original_initial_x':'250','observation_start':'finiteN originalFiniteTurn.epsilon 20',
        'Python_check_is_Lean_proof':False,'acceptance':'decide +kernel'}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true');args=ap.parse_args()
    root=Path.cwd()
    if args.write:
        rows=load(root)
        for b in range(25):(root/FOLDER/f'Batch{b:02d}.lean').write_text(render(b,rows))
    print(json.dumps(check(root),indent=2))
