#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
# ruff: noqa: E501, E701, E702, E401, E741, B023  # reason: in the hand of handmade.py, for its functions; B023: `eta` calls the function it is given at once
"""opaque_files.py 0.3.0 (2026-12-25; 0.3.0): 61 export files, tests of opaque constants, comparisons with `def` among them, written as the exporter writes.

    python3 -I opaque_files.py OUTDIR LIBRARY FUNEXT   LIBRARY: library-4.34.1.ndjson, an export of the constants that Lean's kernel knows by name; FUNEXT: verify-tests/lean-funext.ndjson, with Quot and an axiom
    python3 -I opaque_files.py --many N OUTDIR         many-opaque.ndjson and many-def.ndjson: N constants `D.a`, for timing

expected.tsv says of each file what `proved-core verify`, Lean's kernel, nanoda and con-leche answer (yes, eta: a yes with structure eta, no, declined; after a colon, words of the reason). verify-tests/run.sh asks the first two.

D is an enumeration of two values, D.a and D.b; `same x y` is the theorem forall P : D -> Prop, P x -> P y proved by fun P h => h, so that x = y has to hold by computation. Beside each file that is to get a no because
a value is hidden stands the same with `def` in the place of `opaque`, which is right; but for `reduceBool-value`, beside which stands `reduceBool-right`, opaque too.
"with structure eta too: not accepted: bad" is a line of the command's own that is there only when the second look ran and stopped at `bad`.
"""
import json,sys
from pathlib import Path
sys.dont_write_bytecode=True; sys.path.insert(0,str(Path(__file__).resolve().parent))
from handmade import F, collapse
def grown(lines):  # an F that goes on where the export `lines` ends
    f=F(); f.o=list(lines); path={0:()}; lev={0:'z'}
    for l in lines[1:]:
        z=json.loads(l)
        if 'in' in z:
            w=z.get('str') or z['num']; path[z['in']]=(*path[w['pre']],w.get('str',w.get('i'))); f.n[path[z['in']]]=z['in']
        elif 'il' in z:
            k,v=next((k,v) for k,v in z.items() if k!='il')
            lev[z['il']]=('s',lev[v]) if k=='succ' else ('p','.'.join(map(str,path[v]))) if k=='param' else (k,lev[v[0]],lev[v[1]]); f.l[lev[z['il']]]=z['il']
        elif 'ie' in z: f.t[json.dumps({k:v for k,v in z.items() if k!='ie'},sort_keys=True)]=z['ie']
    return f
if sys.argv[1]=='--many':
    n=int(sys.argv[2]); out=Path(sys.argv[3]); out.mkdir(parents=True,exist_ok=True)
    for k in ('opaque','def'):
        f=F(); f.enum('D',['D.a','D.b']); d=f.c('D'); v=f.c('D.a')
        for i in range(n):
            n_=f.N(f'c{i}'); o={'all':[n_],'levelParams':[],'name':n_,'type':d,'value':v}
            f.w({'opaque':{**o,'isUnsafe':False}} if k=='opaque' else {'def':{**o,'hints':'abbrev','safety':'safe'}})
        f.put(out,f'many-{k}')
    sys.exit()
out=Path(sys.argv[1]); out.mkdir(parents=True,exist_ok=True); want=[]
def put(f,name,answers,what): f.put(out,name); want.append((name,*answers.split('|'),what))
def opaque(f,n,t,v,ps=(),unsafe=False): n_=f.N(n); f.w({'opaque':{'all':[n_],'isUnsafe':unsafe,'levelParams':[f.N(p) for p in ps],'name':n_,'type':t,'value':v}})
def two():
    f=F(); f.enum('D',['D.a','D.b']); return f,f.c('D')
KINDS=(('opaque',opaque),('def',lambda f,n,t,v,ps=(): f.defn(n,t,v,ps)))
YES='yes|yes|yes|yes'
PROJ="declined:the projection names S; the structure's type is T|no:invalid projection|no:Option::unwrap|no:not a structure-like type"
def up(n): return 'z' if n==0 else ('s',up(n-1))
def eta(f,s,x,mk,use):  # use(T, proof): T is forall (s : S) (Q : S -> Prop), Q s -> Q (S.mk s.x), and the proof fun s Q h => h, which is one by structure eta
    Q=f.pi(s,f.sort('z')); use(f.pi(s,Q,f.a(f.v(0),f.v(1)),f.a(f.v(1),mk(x(f.v(2))))),f.lam(s,Q,f.a(f.v(0),f.v(1)),f.v(0)))
NO='no:the declared type|no:mismatch|no:def_eq|no:mismatch'
SECOND='declined:with structure eta too: not accepted: bad|no:mismatch|no:def_eq|no:mismatch'  # the first look declined it and the second, which ran, did not accept it
HELD='declined:1 declined|no:mismatch|no:def_eq|no:mismatch'  # the core does not say no where a recursor or a projection stands at a constant without a value: it declines
# 1. right files
f,d=two(); opaque(f,'c',d,f.c('D.a')); collapse(f,d,f.c('c'),f.c('c'),'t'); put(f,'right-name-and-type',YES,'opaque c : D := D.a, and c = c')
u=('p','u'); f=F(); opaque(f,'c',f.pi(f.sort(u),f.v(0),f.v(1)),f.lam(f.sort(u),f.v(0),f.v(0)),['u']); P=f.sort('z'); f.thm('t',f.pi(P,f.v(0),f.v(1)),f.lam(P,f.a(f.c('c','z'),f.v(0)))); put(f,'right-levels',YES,'opaque c.{u} : (A : Sort u) -> A -> A, used in a proof at u = 0')
f,d=two(); P=f.sort('z'); T=f.pi(P,f.v(0),f.v(1)); idp=f.lam(P,f.v(0),f.v(0)); opaque(f,'p',T,idp); opaque(f,'q',T,idp); collapse(f,T,f.c('p'),f.c('q'),'t'); put(f,'right-two-proofs',YES,'opaque p q : (p : Prop) -> p -> p: two proofs of one proposition are equal, whatever their values are')
f,d=two(); opaque(f,'c',d,f.c('D.a')); opaque(f,'e',d,f.c('c')); collapse(f,d,f.c('e'),f.c('e'),'t'); put(f,'right-opaque-of-opaque',YES,'opaque e : D := c, of an opaque c')
# 2. a value that is used, and the twin with def
for k,decl in KINDS:
    no=k=='opaque'
    f,d=two(); decl(f,'c',d,f.c('D.a')); collapse(f,d,f.c('c'),f.c('D.a')); put(f,f'value-by-rfl-{k}',NO if no else YES,f'{k} c : D := D.a, and c = D.a by computation')
    f,d=two(); decl(f,'c',d,f.c('D.a')); decl(f,'e',d,f.c('D.a')); collapse(f,d,f.c('c'),f.c('e')); put(f,f'two-with-one-value-{k}',NO if no else YES,f'{k} c e : D := D.a, and c = e by computation')
    f,d=two(); ty=f.sort(('s','z')); decl(f,'T',ty,d); f.defn('x',f.c('T'),f.c('D.a')); put(f,f'type-unfolded-{k}',NO if no else YES,f'{k} T : Type := D, and x : T := D.a')
    f,d=two(); decl(f,'c',d,f.c('D.a')); collapse(f,d,f.a(f.c('D.rec',('s','z')),f.lam(d,d),f.c('D.b'),f.c('D.a'),f.c('c')),f.c('D.b')); put(f,f'recursor-at-it-{k}',HELD if no else YES,f'{k} c : D := D.a, and D.rec (fun _ => D) D.b D.a c = D.b by computation')
    f,d=two(); decl(f,'g',f.pi(d,d),f.lam(d,f.v(0))); collapse(f,d,f.a(f.c('g'),f.c('D.a')),f.c('D.a')); put(f,f'function-applied-{k}',NO if no else YES,f'{k} g : D -> D := fun x => x, and g D.a = D.a by computation')
    f,d=two(); decl(f,'c',d,f.c('D.a')); opaque(f,'t',f.pi(f.pi(d,f.sort('z')),f.a(f.v(0),f.c('c')),f.a(f.v(1),f.c('D.a'))),f.lam(f.pi(d,f.sort('z')),f.a(f.v(0),f.c('c')),f.v(0))); put(f,f'value-in-an-opaque-proof-{k}',NO if no else YES,f'{k} c : D := D.a, and an opaque proof of c = D.a by computation')
# 3. wrong opaque constants
f,d=two(); opaque(f,'c',d,f.sort('z')); put(f,'value-of-another-type',NO,'opaque c : D := Prop')
f=F(); P=f.sort('z'); T=f.pi(P,f.v(0)); opaque(f,'bad',T,f.lam(P,f.v(0))); put(f,'proof-of-false',NO,'opaque bad : (p : Prop) -> p := fun p => p')
f=F(); P=f.sort('z'); T=f.pi(P,f.v(0)); opaque(f,'bad',T,f.c('bad')); put(f,'proof-of-false-by-itself','no:unknown constant bad|no:unknown constant|no:not found|no:unknown constant','opaque bad : (p : Prop) -> p := bad')
f,d=two(); f.thm('t',f.pi(f.pi(d,f.sort('z')),f.a(f.v(0),f.c('c')),f.a(f.v(1),f.c('c'))),f.lam(f.pi(d,f.sort('z')),f.a(f.v(0),f.c('c')),f.v(0))); opaque(f,'c',d,f.c('D.a')); put(f,'used-before','no:unknown constant c|no:unknown constant|no:not found|no:unknown constant','c = c, before the record of c')
f,d=two(); opaque(f,'c',d,f.c('D.a')); opaque(f,'c',d,f.c('D.b')); put(f,'declared-twice','no:c is declared twice|no:already declared|no:insert|no:duplicate','opaque c twice')
f,d=two(); opaque(f,'c',d,f.c('D.a'),unsafe=True); put(f,'unsafe-opaque','declined:outside the supported part|yes|declined:unsafe|declined:unsafe','an unsafe opaque constant with a right value')
# 4. structure eta: S with the one field S.x : D
def structure(f,d):
    S_,m_,r_=f.N('S'),f.N('S.mk'),f.N('S.rec'); ty=f.sort(('s','z')); s_=f.c('S'); mt=f.pi(d,s_); mot=f.pi(s_,f.sort(('p','u'))); mn=f.pi(d,f.a(f.v(1),f.a(f.c('S.mk'),f.v(0))))
    rt=f.pi(mot,mn,s_,f.a(f.v(2),f.v(0))); rhs=f.lam(mot,mn,d,f.a(f.v(1),f.v(0))); o={'isUnsafe':False,'levelParams':[]}
    f.w({'inductive':{'ctors':[{**o,'cidx':0,'induct':S_,'name':m_,'numFields':1,'numParams':0,'type':mt}],
     'recs':[{'all':[S_],'isUnsafe':False,'k':False,'levelParams':[f.N('u')],'name':r_,'numIndices':0,'numMinors':1,'numMotives':1,'numParams':0,'rules':[{'ctor':m_,'nfields':1,'rhs':rhs}],'type':rt}],
     'types':[{**o,'all':[S_],'ctors':[m_],'isRec':False,'isReflexive':False,'name':S_,'numIndices':0,'numNested':0,'numParams':0,'type':ty}]}})
    return s_,(lambda t: f.T({'proj':{'idx':0,'struct':t,'typeName':S_}})),(lambda x: f.a(f.c('S.mk'),x))
f,d=two(); s,x,mk=structure(f,d); opaque(f,'s',s,mk(f.c('D.a'))); collapse(f,s,f.c('s'),mk(x(f.c('s'))),'t'); put(f,'eta-of-an-opaque-value','eta:"t"|yes|yes|yes','opaque s : S := S.mk D.a, and s = S.mk s.x, which structure eta gives without the value')
for k,decl in KINDS:
    no=k=='opaque'
    f,d=two(); s,x,mk=structure(f,d); decl(f,'s',s,mk(f.c('D.a'))); collapse(f,d,x(f.c('s')),f.c('D.a')); put(f,f'eta-field-{k}',HELD if no else YES,f'{k} s : S := S.mk D.a, and s.x = D.a by computation')
    f,d=two(); s,x,mk=structure(f,d); eta(f,s,x,mk,lambda T,pr: decl(f,'e',T,pr)); decl(f,'c',s,mk(f.c('D.a'))); collapse(f,s,f.c('c'),mk(f.c('D.a')))
    put(f,f'eta-then-value-{k}',SECOND if no else 'eta:"e"|yes|yes|yes',f'{k} e : s = S.mk s.x for every s, which needs structure eta; {k} c : S := S.mk D.a; and c = S.mk D.a by computation: the second look asks whether c.x = D.a, and it too hides values')
    f,d=two(); s,x,mk=structure(f,d); eta(f,s,x,mk,lambda T,pr: decl(f,'c',s,f.a(f.lam(T,mk(f.c('D.a'))),pr))); collapse(f,s,f.c('c'),mk(x(f.c('c'))),'t')
    put(f,f'own-value-eta-right-{k}',f'eta:"c"{", " + chr(34) + "t" + chr(34) if no else ""}|yes|yes|yes',f'{k} c : S := (fun _ => S.mk D.a) e, where e is accepted with structure eta only, and c = S.mk c.x')
    f,d=two(); s,x,mk=structure(f,d); eta(f,s,x,mk,lambda T,pr: decl(f,'c',s,f.a(f.lam(T,mk(f.c('D.a'))),pr))); collapse(f,s,f.c('c'),mk(f.c('D.a')))
    put(f,f'own-value-eta-leak-{k}',SECOND if no else 'eta:"c"|yes|yes|yes',f'{k} c : S := (fun _ => S.mk D.a) e, as before, and c = S.mk D.a by computation')
    f,d=two(); s,x,mk=structure(f,d); eta(f,s,x,mk,lambda T,pr: f.defn('g',s,f.a(f.lam(T,mk(f.c('D.b'))),pr))); decl(f,'c',d,f.c('D.a')); collapse(f,d,f.a(f.c('D.rec',('s','z')),f.lam(d,d),f.c('D.b'),f.c('D.a'),f.c('c')),f.c('D.b'))
    put(f,f'after-eta-definition-{k}',SECOND if no else 'eta:"g"|yes|yes|yes',f'a def that needs structure eta, after which every record is checked again; {k} c : D := D.a, and D.rec (fun _ => D) D.b D.a c = D.b by computation')
    f=grown(Path(sys.argv[3]).read_text(encoding='utf-8').splitlines()); f.enum('D',['D.a','D.b']); d=f.c('D'); decl(f,'c',d,f.c('D.a')); collapse(f,d,f.c('c'),f.c('D.a')); put(f,f'beside-axioms-{k}',NO if no else YES,f'funext, over Quot and Quot.sound; {k} c : D := D.a, and c = D.a by computation')
    f,d=two(); s,x,mk=structure(f,d); decl(f,'T',f.sort(('s','z')),s); f.defn('g',f.pi(f.c('T'),d),f.lam(f.c('T'),x(f.v(0)))); put(f,f'projection-at-opaque-type-{k}',PROJ if no else YES,f'{k} T : Type := S, and fun x : T => x.x')
    f,d=two(); decl(f,'c',d,f.a(f.lam(f.sort(up(7)),f.c('D.a')),f.sort(up(6)))); put(f,f'high-levels-{k}','declined:the file\'s universe levels do not stay below 4|yes|yes|yes',f'{k} c : D := (fun _ : Sort 7 => D.a) (Sort 6): right, and above the bounds that verify tries')
# 5. a constant that Lean's kernel knows by name, and one that such a constant is made of, over Lean's own
L=Path(sys.argv[2]).read_text(encoding='utf-8').splitlines(); nm={0:''}
for z in map(json.loads,L[1:]):
    if 'in' in z: w=z.get('str') or z.get('num'); nm[z['in']]=(nm[w['pre']]+'.' if w['pre'] else '')+str(w.get('str',w.get('i')))
J=lambda d: json.dumps(d,sort_keys=True,separators=(',',':'),ensure_ascii=False)
# (the library up to the constant named second)
for name,upto,said in (('Nat.add','Nat.add','declined:Nat.add is an opaque constant|yes|yes|no:certified Nat operation'),('Nat.pred','Nat.sub','declined:Nat.pred is an opaque constant|yes|yes|no:certified Nat operation'),('String.ofList','String.ofList','declined:String.ofList is an opaque constant|yes|yes|yes')):
    M=[]; n=0
    for l in L:
        z=json.loads(l)
        if 'def' in z and nm[z['def']['name']]==name: q=z['def']; l=J({'opaque':{'all':q['all'],'isUnsafe':False,'levelParams':q['levelParams'],'name':q['name'],'type':q['type'],'value':q['value']}}); n+=1
        M.append(l)
        if 'def' in z and nm[z['def']['name']]==upto: break
    else: sys.exit(upto)
    assert n==1,name
    (out/f'kernel-{name}.ndjson').write_text('\n'.join(M)+'\n',encoding='utf-8'); want.append((f'kernel-{name}',*said.split('|'),f"Lean's own {name}, with its own value, declared opaque"+('' if name==upto else f', and {upto}, which is made of it')))
def cut(n):  # the library up to the inductive type n
    i=next(i for i,l in enumerate(L) if 'inductive' in l and nm[json.loads(l)['inductive']['types'][0]['name']]==n); return L[:i+1]
f=grown(L); n_=f.c('Nat'); opaque(f,'c',n_,f.a(f.c('Nat.succ'),f.c('Nat.zero'))); collapse(f,n_,f.a(f.c('Nat.add'),f.c('c'),f.c('Nat.zero')),f.c('c'),'t'); put(f,'operations-and-opaque',YES,"all of the library's constants that Lean's kernel knows by name, opaque c : Nat := 1, and Nat.add c 0 = c by computation")
f=grown(cut('Bool')); b=f.c('Bool'); opaque(f,'Lean.reduceBool',f.pi(b,b),f.lam(b,f.v(0))); f.defn('c',b,f.c('Bool.true')); collapse(f,b,f.a(f.c('Lean.reduceBool'),f.c('c')),f.a(f.c('Lean.reduceBool'),f.c('Bool.true')),'t'); put(f,'reduceBool-right',YES,"Lean.reduceBool, opaque as in Lean's library, over Lean's own Bool, and reduceBool c = reduceBool true for c := true")
f=grown(cut('Bool')); b=f.c('Bool'); opaque(f,'Lean.reduceBool',f.pi(b,b),f.lam(b,f.v(0))); f.defn('c',b,f.c('Bool.true')); collapse(f,b,f.a(f.c('Lean.reduceBool'),f.c('c')),f.c('Bool.true')); put(f,'reduceBool-value',NO,"the same, and reduceBool c = true, which a kernel up to that of 4.34.1 finds by running compiled code; 4.36.0's has no such rule")
# 6. arithmetic at an opaque number, by the constructors and by the numbers that Lean's kernel computes with itself
for k,decl in KINDS:
    f=grown(L); n_=f.c('Nat'); s1=f.a(f.c('Nat.succ'),f.c('Nat.zero')); decl(f,'c',n_,s1); collapse(f,n_,f.a(f.c('Nat.add'),f.c('c'),s1),f.a(f.c('Nat.succ'),s1)); put(f,f'sum-by-constructors-{k}',NO if k=='opaque' else YES,f'{k} c : Nat := succ zero, and Nat.add c (succ zero) = succ (succ zero) by computation')
    f=grown(L); n_=f.c('Nat'); decl(f,'c',n_,f.nat(1)); collapse(f,n_,f.a(f.c('Nat.add'),f.c('c'),f.nat(1)),f.nat(2)); put(f,f'sum-by-numbers-{k}',NO if k=='opaque' else YES,f'{k} c : Nat := 1, and Nat.add c 1 = 2 by computation, in numbers')
# 7. the names that Lean's kernel takes off binder types; outParam alone is among the library's parts that verify asks for
def annotation(f,name,decl):
    u=('p','u'); decl(f,name,f.pi(f.sort(u),f.sort(u)),f.lam(f.sort(u),f.v(0)),['u'])
def annotated(f,name):  # inductive P (A : name Type) : Type | mk, and its recursor as Lean writes it, the annotation taken off
    P_,m_,r_=f.N('P'),f.N('P.mk'),f.N('P.rec'); ty=f.sort(('s','z')); an=f.a(f.c(name,('s',('s','z'))),ty); o={'isUnsafe':False,'levelParams':[]}
    at=lambda i: f.a(f.c('P'),f.v(i)); mot=f.pi(at(0),f.sort(('p','u'))); mn=f.a(f.v(0),f.a(f.c('P.mk'),f.v(1)))
    f.w({'inductive':{'ctors':[{**o,'cidx':0,'induct':P_,'name':m_,'numFields':0,'numParams':1,'type':f.pi(an,at(0))}],
     'recs':[{'all':[P_],'isUnsafe':False,'k':False,'levelParams':[f.N('u')],'name':r_,'numIndices':0,'numMinors':1,'numMotives':1,'numParams':1,'rules':[{'ctor':m_,'nfields':0,'rhs':f.lam(ty,mot,mn,f.v(0))}],'type':f.pi(ty,mot,mn,at(2),f.a(f.v(2),f.v(0)))}],
     'types':[{**o,'all':[P_],'ctors':[m_],'isRec':False,'isReflexive':False,'name':P_,'numIndices':0,'numNested':0,'numParams':1,'type':f.pi(an,ty)}]}})
for k,decl in KINDS:
    for name in ('semiOutParam','outParam'):
        no=k=='opaque' and name=='outParam'
        f=F(); annotation(f,name,decl); put(f,f'{name}-alone-{k}','declined:outParam is an opaque constant|yes|yes|yes' if no else YES,f'{k} {name}.{{u}} : Sort u -> Sort u := fun A => A, as in Lean\'s library but for the word opaque')
        f=F(); annotation(f,name,decl); annotated(f,name); put(f,f'{name}-in-a-block-{k}',YES if k=='def' else 'declined:3 members of 1 declined|no:does not match inductive|no:def_eq|no:application type mismatch',f'the same, and inductive P (A : {name} Type) : Type | mk, with the recursor that Lean makes: in it A : Type')
for k,decl in KINDS:  # on a field: the recursor that Lean's kernel makes has x : D where S.mk asks for a semiOutParam D, and Lean refuses it when that is another type
    f,d=two(); annotation(f,'semiOutParam',decl); s_=f.c('S'); an=f.a(f.c('semiOutParam',('s','z')),d); S_,m_,r_=f.N('S'),f.N('S.mk'),f.N('S.rec'); ty=f.sort(('s','z')); o={'isUnsafe':False,'levelParams':[]}
    mot=f.pi(s_,f.sort(('p','u'))); mn=f.pi(d,f.a(f.v(1),f.a(f.c('S.mk'),f.v(0))))
    f.w({'inductive':{'ctors':[{**o,'cidx':0,'induct':S_,'name':m_,'numFields':1,'numParams':0,'type':f.pi(an,s_)}],
     'recs':[{'all':[S_],'isUnsafe':False,'k':False,'levelParams':[f.N('u')],'name':r_,'numIndices':0,'numMinors':1,'numMotives':1,'numParams':0,'rules':[{'ctor':m_,'nfields':1,'rhs':f.lam(mot,mn,d,f.a(f.v(1),f.v(0)))}],'type':f.pi(mot,mn,s_,f.a(f.v(2),f.v(0)))}],
     'types':[{**o,'all':[S_],'ctors':[m_],'isRec':False,'isReflexive':False,'name':S_,'numIndices':0,'numNested':0,'numParams':0,'type':ty}]}})
    put(f,f'semiOutParam-on-a-field-{k}',YES if k=='def' else 'declined:3 members of 1 declined|no:application type mismatch|no:def_eq|no:application type mismatch',f'{k} semiOutParam, and inductive S : Type | mk (x : semiOutParam D), with the recursor that Lean makes: in it x : D')
for k,decl in KINDS:  # on the binder of a reflexive field's hypothesis: Lean's kernel takes it off there too; our comparison leaves it (InductSpec.lean says so), so the file's recursor has it. With it opaque this is a file with a yes that Lean refuses
    f,d=two(); annotation(f,'semiOutParam',decl); w_=f.c('W'); an=f.a(f.c('semiOutParam',('s','z')),d); W_,m_,r_=f.N('W'),f.N('W.mk'),f.N('W.rec'); ty=f.sort(('s','z')); o={'isUnsafe':False,'levelParams':[]}
    fld=f.pi(an,w_); mot=f.pi(w_,f.sort(('p','u'))); mn=f.pi(fld,f.pi(an,f.a(f.v(2),f.a(f.v(1),f.v(0)))),f.a(f.v(2),f.a(f.c('W.mk'),f.v(1))))
    rhs=f.lam(mot,mn,fld,f.a(f.v(1),f.v(0),f.lam(an,f.a(f.c('W.rec',('p','u')),f.v(3),f.v(2),f.a(f.v(1),f.v(0))))))
    f.w({'inductive':{'ctors':[{**o,'cidx':0,'induct':W_,'name':m_,'numFields':1,'numParams':0,'type':f.pi(fld,w_)}],
     'recs':[{'all':[W_],'isUnsafe':False,'k':False,'levelParams':[f.N('u')],'name':r_,'numIndices':0,'numMinors':1,'numMotives':1,'numParams':0,'rules':[{'ctor':m_,'nfields':1,'rhs':rhs}],'type':f.pi(mot,mn,w_,f.a(f.v(2),f.v(0)))}],
     'types':[{**o,'all':[W_],'ctors':[m_],'isRec':True,'isReflexive':True,'name':W_,'numIndices':0,'numNested':0,'numParams':0,'type':ty}]}})
    put(f,f'semiOutParam-on-a-hypothesis-{k}',YES if k=='def' else 'yes|no:application type mismatch|yes|yes',f'{k} semiOutParam, and inductive W : Type | mk (f : semiOutParam D -> W), the annotation left on the binder of the hypothesis, where Lean takes it off')
(out/'expected.tsv').write_text(''.join('\t'.join(w)+'\n' for w in want),encoding='utf-8')
print(len(want),'files')
