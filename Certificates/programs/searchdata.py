"""The Lean modules of the search, from their short form.

The search is a tree: a state (a partial triangulation) and a step that closes it or replaces it by all of its children.
For the vertex degrees 4 to 7 Lean checks many paths of this tree side by side; the modules contain the paths, block by
block, as compressed text (modules L/C...). For the search from a vertex of degree 8 the tree is checked in pieces
("units", modules L/E...). The short form *.units contains only the choices that were made in the search and what cannot
be computed from them. units.c runs the search again along these choices and computes the rest.
Nothing has to be trusted here: Lean checks the modules, and unpack.py compares them with MANIFEST.sha256.

    unpack(data, directory)    the modules of one file as a dictionary {file name: text}
    last_theorems()            the modules L/C..Z.., in which the blocks are put together

The tables parts.txt (which roots are in which module), parts8.txt (the same for a vertex of degree 8), classes.txt (the
numbers of the vertices of each degree) and roots.txt (sizes) and the program units are prepared by native.py.
"""
import native
import struct,re,os
DN=4096; KT='KU'
zs=lambda l:'['+', '.join(map(str,l))+']'
def parts(f): return {q[0]:(int(q[1]),int(q[2]),int(q[3]),list(map(int,q[4:]))) for q in (l.split() for l in open(f)) if q}
def classes(f): return {int(q[0]):(list(map(int,q[1:5])),int(q[5])) for q in (l.split() for l in open(f)) if q}
head=lambda c,R,x:f'\n/-! # Class {c}, root{"s" if len(R)>1 else ""} {", ".join(map(str,R[:8]))}{" …" if len(R)>8 else ""}: {x} (written by work/C/rep/lanes/prod31.py) -/\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\nset_option linter.all false\nnoncomputable section\n'
I='import Tammes.LaneG\nimport Tammes.LaneT\n'
imp=lambda c,ba:I+f'import N31.B.C{c:02d}W\nimport N31.B.MapsO{ba}\nimport N31.L.Cut\nimport N31.ColFin\n'
def decoded(b):
    """the output of `units d`: a list of groups (class number, [(root, word, blocks, words, first state, text of the words, texts of the blocks)])"""
    p=0; o=[]
    def i4():
        nonlocal p
        p+=4; return struct.unpack_from('<I',b,p-4)[0]
    def tx():
        nonlocal p
        l=i4(); p+=l; return b[p-l:p].decode()
    while p<len(b):
        assert i4()==1; k=i4(); n=i4(); R=[(i4(),i4(),i4()) for _ in range(n)]; g=[]
        for r,w,_ in R: nb=i4(); M=i4(); s=tx(); d=tx(); g.append((r,w,nb,M,s,d,[tx() for _ in range(nb)]))
        o.append((k,g))
    return o
def root(c,q,ba,rd):
    """data part and blocks of a root"""
    r,w,nb,M,first,keys,X=q; C=f'C{c:02d}'; ns=f'N31.L.{C}'
    S=f'namespace {ns}.r{r}\nopen Tammes.Lane\nlane_dict N31.B.{C}.C0 "{keys}"\n'+first+f'def D : Tr := ⟨nth dd 0, nth dd 1, nth dd 2⟩\ndef R : Rt := mkRt lab0 all0 nd0 q0 t0 p00 p01 p02 p03 p04 g0 l0 n0 (nth x0 0) (nth x0 1) (nth x0 2) rs0 F bs0 D (tst (N31.Fin.J31 N31.B.Jo{ba}) (Tammes.Big.Rep.mix N31.B.{KT} (Tammes.Big.Rep.rep N31.B.{C}.Tb {192+8*rd} {rd})))\n'
    S+=''.join(f'theorem d{k} : Raw.dictOk N31.B.{C}.C0 D {a} {min(DN,M-a)} = true := by decide +kernel\n' for k,a in enumerate(range(0,M,DN)))+f'end {ns}.r{r}\n'
    return S,[f'namespace {ns}.r{r}.b{k}\nopen Tammes.Lane\nlane_block {ns}.r{r} "{X[k]}"\ntheorem ok : Raw.chk {ns}.r{r}.R B = true := by decide +kernel\ntheorem v : B.v = {1 if k==nb-1 else 0} := rfl\ntheorem hf : get B.d (Nat.add (len B.l) 9) = fs := by decide +kernel\ntheorem hl : get B.d (Nat.add (len B.l) 10) = ls := by decide +kernel\nend {ns}.r{r}.b{k}\n' for k in range(nb)]
def write(out,n,PL,prof,g):
    """part n of kind G or R into the dictionary out, name -> text; returns {root: (word, blocks, words)}"""
    c,ba,nm,R=PL[n]; rd=prof[c][1]; assert [q[0] for q in g]==R,n
    if n[3]=='G':
        S=B=''
        for q in g: s,b=root(c,q,ba,rd); S+=s; B+='\n'.join(b)
        out[f'{n}.lean']=(imp(c,ba)+head(c,R,'data, pairs and paths')+S+B+'end\n')
    else:
        s,b=root(c,g[0],ba,rd); k=len(b); out[f'{n}S.lean']=(imp(c,ba)+head(c,R,'data and pairs')+s+'end\n')
        for j in range(nm): out[f'{n}U{j}.lean']=(I+f'import N31.L.{n}S\n'+head(c,R,f'paths, part {j}')+'\n'.join(b[k*j//nm:k*(j+1)//nm])+'end\n')
    return {q[0]:(q[1],q[2],q[3]) for q in g}
def last(out,n,PL,prof,meta):
    """part n of kind Z, after all parts of its roots; meta: {(class, root): (word, blocks, words)}"""
    c,_,_,R=PL[n]; T,rd=prof[c]; C=f'C{c:02d}'; ns=f'N31.L.{C}'; im=[]; ba={}; o=''
    for m,(d,b,nm,Q) in PL.items():
        if d==c and m[3]!='Z' and set(Q)&set(R): im+=[m] if m[3]=='G' else [f'{m}U{j}' for j in range(nm)]; ba.update({r:b for r in Q})
    for r in R:
        w,nb,M=meta[c,r]; W=[4+(w>>2*(rd-1-i)&3) for i in range(rd)]; nd=len(range(0,M,DN))
        o+=f'namespace {ns}.r{r}\nopen Tammes Tammes.Lane Tammes.Big\ntheorem dic : Dict N31.B.{C}.C0 D {M} := '+'('*nd+'Dict.zero'+''.join(f'.more d{k})' for k in range(nd))+'\n'
        o+=f'theorem data : rtB 31 N31.B.{C}.C0.c {M} {zs(T)} {zs(W)} lab0 all0 nd0 q0 t0 p00 p01 p02 p03 p04 g0 l0 n0 (nth x0 0) (nth x0 1) (nth x0 2) rs0 F bs0 D = true := by decide +kernel\ndef L{nb} : List Blk := []\ntheorem lk{nb-1} : Link R b{nb-1}.B L{nb} := Link.last b{nb-1}.ok b{nb-1}.v\n'
        for k in range(nb-2,-1,-1): o+=f'def L{k+1} : List Blk := b{k+1}.B :: L{k+2}\ntheorem lk{k} : Link R b{k}.B L{k+1} := Link.cons b{k}.ok b{k}.v (b{k}.hl.trans (Eq.trans rfl b{k+1}.hf.symm)) lk{k+1}\n'
        o+=f'end {ns}.r{r}\nnamespace {ns}\ntheorem c{r} : Tammes.Big.Rep.ClosedR 31 N31.B.{C}.C0 (N31.Fin.J31 N31.B.Jo{ba[r]}) N31.B.{KT} (Tammes.Big.Rep.rep N31.B.{C}.Tb {192+8*rd} {rd}) {zs(T)} {zs(W)} :=\n  Tammes.Lane.closed (Tammes.Lane.rtOk_of r{r}.data r{r}.dic Tammes.Lane.tst_ok) (Bs := r{r}.b0.B :: r{r}.L1) ⟨rfl, r{r}.lk0⟩\nend {ns}\n'
    out[f'{n}.lean']=('import Tammes.LaneE2\n'+''.join(f'import N31.L.{m}\n' for m in im)+head(c,R,'closed by the search side by side')+o+'end\n')

# ---------- one vertex of degree 8: units one by one, as for 25 points ----------
def parts8(f): return {f'E{int(q[0]):02d}{q[1]}':(int(q[0]),q[3],list(map(int,q[4:]))) for q in (l.split() for l in open(f)) if q}
HD='set_option maxRecDepth 100000\nset_option Elab.async false\nset_option linter.unusedVariables false\n'
def write8(out,g,P8,T,b):
    """group g: first states, units, theorems; T: numbers of the degrees (the vertex of degree 8 counts as one of degree 7); b: the output of `units d` for the group"""
    c,batch,rs=P8[g]; p=0; J=f'(N31.Fin.J31 J{batch})'; nm=f'E{c:02d}'
    def i4():
        nonlocal p
        p+=4; return struct.unpack_from('<I',b,p-4)[0]
    def tx():
        nonlocal p
        l=i4(); p+=l; return b[p-l:p]
    assert i4()==8; i4(); n=i4(); R=[(i4(),i4(),i4()) for _ in range(n)]; assert [r for r,_,_ in R]==rs,g; M=[i4() for _ in range(i4())]; S=tx().decode(); Z=[tx().decode() for _ in M]; rf=tx(); assert p==len(b) and sum(M)==sum(u for _,_,u in R)
    a=[T[0],T[1],T[2],T[3]-1]; ttl=f'\n/-! # One vertex of degree 8, the others: {a} vertices of degree 4, 5, 6, 7; %s (written by work/C/rep/lanes/prod8.py) -/\n\n'; op=f'noncomputable section\nnamespace N31.L.{nm}\nopen N31.B Tammes Tammes.Big\n'; end=f'end N31.L.{nm}\nend\n'
    out[f'{g}S.lean']=('import Tammes.BigText2\nimport N31.B.Data8\n'+ttl%'first states of the units. Init only'+HD+op+f'packedC "{S}"\n'+end)
    ms=[f'{r}_{k}' for r,_,u in R for k in range(u)]; q=0
    for j,m in enumerate(M):
        out[f'{g}U{j}.lean']=(f'import N31.L.{g}S\nimport N31.B.Maps{batch.upper()}\nimport Tammes.ColBulkText\nimport N31.L.Cut8\nimport N31.ColFin\n'+ttl%f'units, part {j}. Init only'+HD+op+f'packedN "{Z[j]}"\n'+''.join(f'theorem u{x} : (Fast.runs0 C8 (Fast.hookF {J} KU8 E{x}) s{x} (.cons w{x} b{x} h{x} .nil)).done = true := by decide +kernel\n' for x in ms[q:q+m])+end); q+=m
    o=[]; q=0
    for r,w,u in R:
        for k in range(u):
            m,=struct.unpack_from('<H',rf,q); A=struct.unpack_from(f'<{2*m}H',rf,q+2); q+=2+4*m; x=f'{r}_{k}'
            o.append(f'theorem a{x} : Closes 31 C8 {J} KU8 w{x} b{x} h{x} := Fast.unit_shut0 u{x} '+('⟨'+', '.join(f'a{A[2*i]}_{A[2*i+1]}' for i in range(m))+', trivial⟩' if m else 'trivial')+'\n')
        W=zs([4+(w>>2*(7-i)&3) for i in range(8)]); o.append(f'theorem c{r} : Closed8 31 {J} KU8 {zs(T)} {W} := closed8_shut (by decide +kernel : encB w{r}_{u-1} (Wide.stV {W} (Wide.cn {zs(T)})) = true) (cn_le (by decide)) a{r}_{u-1}\n')
    assert q==len(rf); out[f'{g}.lean']=('import Tammes.BigEight\nimport Tammes.FastPlainRun\n'+''.join(f'import N31.L.{g}U{j}\n' for j in range(len(M)))+ttl%'the roots of the group are closed'+'set_option maxRecDepth 100000\nset_option Elab.async false\nnoncomputable section\n'+f'namespace N31.L.{nm}\nopen N31.B Tammes Tammes.Big Tammes.Big.W\n'+''.join(o)+end)

# ---------- the files of the folder Certificates ----------
import json,subprocess,tempfile
REPORT=[]
def tables(d):
    """the small tables beside the programs"""
    PL=parts(d+'/parts.txt'); return PL,parts8(d+'/parts8.txt'),classes(d+'/classes.txt'),{(int(q[0]),int(q[1])):tuple(map(int,q[2:])) for q in (l.split() for l in open(d+'/roots.txt'))}
def modules_of(data,d,program=None,work=None):
    """the modules of one packed file, name -> text; d: the folder with the tables and search31.case; program: the folder with the compiled program `units`; work: a folder for two intermediate files"""
    if work is None:
        with tempfile.TemporaryDirectory() as t: return modules_of(data,d,program,t)
    PL,P8,prof,meta=tables(d); n,=struct.unpack_from('<I',data,4); assert data[:4]==b'TL31'; H=json.loads(data[8:8+n]); p=8+n; out={}
    for name,l in H:
        with open(work+'/a','wb') as f: f.write(data[p:p+l])
        p+=l; REPORT.append(subprocess.run([(program or d)+'/units','d',d+'/search31.case',work+'/a',work+'/b'],check=True,stdout=subprocess.PIPE,universal_newlines=True).stdout)
        with open(work+'/b','rb') as f: b=f.read()
        if name[0]=='E': write8(out,name,P8,P8T(d,name),b)
        else:
            for r,q in write(out,name,PL,prof,decoded(b)[0][1]).items(): assert meta[PL[name][0],r]==q,(name,r)
    assert p==len(data); return out
def P8T(d,g):
    """the numbers of the degrees of the class of a group E<c>..: the last entries of search31.case are the classes with a vertex of degree 8"""
    b=open(d+'/search31.case','rb').read(); q=[]
    while True:
        x=struct.unpack_from('<6I',b,len(b)-24*(len(q)+1))
        if x[5]!=8 or x[0]!=147-len(q): break
        q.append(x)
        if x[0]==100: break
    return list({x[0]-100:x[1:5] for x in q}[int(g[1:3])])
def lasts(d):
    """the modules with the last theorems of the roots"""
    PL,_,prof,meta=tables(d); out={}
    for n in PL:
        if n[3]=='Z': last(out,n,PL,prof,meta)
    return out


# ---------- the interface for unpack.py ----------
FOLDER=lambda: os.path.dirname(native.path('units'))
def unpack(data,directory): return {'L/'+name: text for name,text in modules_of(data,FOLDER()).items()}
def last_theorems(): return lasts(FOLDER())
