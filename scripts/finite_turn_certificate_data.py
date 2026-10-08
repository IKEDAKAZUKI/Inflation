#!/usr/bin/env python3
"""Reproduce the literal finite Lean inputs from archived integer candidates.
This is a data/provenance check. Lean's closed arithmetic theorems and the
original-ODE soundness theorems provide the mathematical certificates.
"""
from pathlib import Path,PurePosixPath
from fractions import Fraction
import hashlib,json,zipfile
FIELDS={'alpha':'alpha','beta':'beta','expOn':'exp_on','expOff':'exp_off',
        'tanhOn':'turn_on','tanhOff':'turn_off','turn':'turn','heavy':'heavy'}
PHASE=['(0,0)','(0,1)','(1,0)','(1,1)']

def rat(pair):
    a,b=pair
    if type(a) is not int or type(b) is not int or b<=0:raise ValueError('Invalid rational candidate')
    return f'({a}/{b}:ℚ)'
def ints(values):
    if len(values)!=21 or any(type(x) is not int for x in values):raise ValueError('Expected 21 integer coefficients')
    return '['+','.join(str(x) if x>=0 else '('+str(x)+')' for x in values)+']'
def matrix(P):
    if len(P)!=4 or any(len(row)!=4 for row in P):raise ValueError('Expected original four-dimensional matrix')
    lines=['fun i j =>']
    for a in range(4):
        lines.append(('    if ' if a==0 else '    else if ')+f'i={PHASE[a]} then')
        for b in range(3):
            lines.append(('      if ' if b==0 else '      else if ')+f'j={PHASE[b]} then {ints(P[a][b])}')
        lines.append('      else '+ints(P[a][3]))
    lines.append('    else []')
    return '\n'.join(lines)
def term(c):
    if not 4<=c['width_exp']<=12:raise ValueError('Changed certificate format')
    values=[f'left := {rat(c["a"])}',f'widthExp := {c["width_exp"]}',
            'propagator := '+matrix(c['P'])]
    values += [name+' := '+ints(c['signals'][key]) for name,key in FIELDS.items()]
    return '{ '+',\n  '.join(values)+' }'
def render_batch(batch,cells):
    start=batch*32;items=cells[start:start+32]
    if not items:raise ValueError('Empty batch')
    text='import Mukanov.FiniteTurn.RationalCellData\n'
    if batch>=3:text+=f'import Mukanov.FiniteTurn.Cells.Batch{batch-3:02d}\n'
    text+='\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 10000000\nnamespace Mukanov\n\n'
    names=[]
    for j,c in enumerate(items,start):
        name=f'originalCell{j:04d}';names.append(name)
        text+=f'def {name} : FiniteTurnCellData :=\n'+term(c)+'\n\n'
        text+=f'theorem original_cell_{j:04d}_valid : {name}.Valid := by decide +kernel\n\n'
    text+=f'def originalCellsBatch{batch:02d} : List FiniteTurnCellData := ['+','.join(names)+']\n\n'
    text+=f'theorem original_cells_batch{batch:02d}_valid : ∀ c ∈ originalCellsBatch{batch:02d},c.Valid := by\n'
    text+='  intro c hc\n'
    text+=f'  simp only [originalCellsBatch{batch:02d},List.mem_cons,List.not_mem_nil,or_false] at hc\n'
    text+='  rcases hc with '+' | '.join('rfl' for _ in names)+'\n'
    for j in range(start,start+len(names)):text+=f'  · exact original_cell_{j:04d}_valid\n'
    return text+'\nend Mukanov\n'

def load_cells(root):
    data=json.loads((root/'paper/REVIEW_V46_CELL_DATA.json').read_text())
    archive=root/data['archive']
    if hashlib.sha256(archive.read_bytes()).hexdigest()!=data['archive_sha256']:raise ValueError('Candidate archive changed')
    with zipfile.ZipFile(archive) as z:
        if len(z.infolist())!=619 or sum(x.file_size for x in z.infolist())>30_000_000:raise ValueError('Unexpected archive size')
        if any(PurePosixPath(n).is_absolute() or '..' in PurePosixPath(n).parts for n in z.namelist()):raise ValueError('Unsafe archive member')
        if z.testzip() is not None:raise ValueError('Candidate archive CRC failure')
        index=json.loads(z.read('INDEX.json'))
        if len(index['records'])!=618 or index['order']!=20 or index['dyadic_bits']!=128:raise ValueError('All original cells and fixed precision are mandatory')
        cells=[];previous_right=None
        for i,item in enumerate(index['records']):
            if item['file']!=f'cell_{i:05d}.json':raise ValueError('Cell ordering changed')
            raw=z.read(item['file'])
            if hashlib.sha256(raw).hexdigest()!=item['sha256']:raise ValueError('Candidate cell hash mismatch')
            c=json.loads(raw)
            if item['cell']!=i:raise ValueError('Wrong cell identifier')
            a=Fraction(*c['a']);b=Fraction(item['b'])
            if a!=Fraction(item['a']):raise ValueError('Wrong original left endpoint')
            if b-a!=Fraction(1,2**c['width_exp']):raise ValueError('Incorrect cell radius')
            if i and a!=previous_right:raise ValueError('Gap in candidate cells')
            previous_right=b
            cells.append(c)
        if Fraction(*cells[0]['a'])!=-6 or previous_right!=6:raise ValueError('Changed original frame range')
    return cells

def check(root):
    cells=load_cells(root)
    for b in range(20):
        p=root/f'Mukanov/FiniteTurn/Cells/Batch{b:02d}.lean'
        if not p.is_file() or p.read_text()!=render_batch(b,cells):raise ValueError('Literal Lean data differs from archive: '+str(p))
    return {'cells':618,'batches':20,'degree':20,'dyadic_bits':128,'reproduced_Lean_sources':True,
        'standalone_numerical_check_is_Lean_proof':False,'parallel_dependency_lanes':3}
if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))
