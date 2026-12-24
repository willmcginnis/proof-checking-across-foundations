#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# (Apache-2.0 only: it writes out the types Nat and Bool of Lean's library, https://github.com/leanprover/lean4, released under the Apache License, Version 2.0. The rest is ours.)
# ruff: noqa: E501, E701, E702, E401, E741  # reason: in the hand of handmade.py, for its functions
"""kernel_files.py 0.2.2 (2026-12-24; 0.2.2: which files the check itself rejects or declines; 0.2.1: words for every refusal; 0.2.0: Bool.true, a statement that Lean refuses, the order of constructors): export files that try what Lean's kernel does by itself: by a constant's name, or beyond the rules that the check follows. For the table "What Lean's kernel does by itself" in docs/what-a-yes-rests-on.md.

    python3 -I kernel_files.py OUTDIR SUBJECT        SUBJECT: an export with Lean's own Nat.pow and without axioms; verify-tests/run.sh cuts one from library-4.36.0.ndjson.xz

expected.tsv says of each file what proved-core, Lean 4.36.0's kernel, nanoda and con-leche answer (yes, no, or declined; after a colon, words of the reason; of proved-core `no:the check` and `declined:the check`: its check of the declarations rejects the file, exit code 1 of `verify`, or declines it, exit code 2; that verdict comes before one about names), and what it is. The files name-* are over Lean's own Nat in groups 1 and 2:
  a theorem `forall P : Nat -> Prop, P x -> P y`, proved by `fun P h => h`, is x = y by computation.
"""
import json,sys
from pathlib import Path
sys.dont_write_bytecode=True; sys.path.insert(0,str(Path(__file__).resolve().parent))
from handmade import F, chain, collapse, right_nat
out=Path(sys.argv[1]); out.mkdir(parents=True,exist_ok=True); want=[]
def told(answers): return [a.replace('_by_name',' by name').replace('knows_','knows ').replace('reserved_prefix','reserved prefix').replace('the_check','the check').replace('no_proposition','no proposition') for a in answers.split()]
def put(f,name,answers,what): f.put(out,name); want.append((name,*told(answers),what))
def op(f,name,k,res='Nat'):  # fun a b => a (k=1) or b (k=0)
    n=f.c('Nat'); f.defn(name,f.pi(n,n,n),f.lam(n,n,f.v(k)))
def ap(f,o,x,y): return f.a(f.c(o),x,y)
def same(f,x,y): collapse(f,f.c('Nat'),x,y)
# 1. the operations of reduce_nat, declared as fun a b => a, with no number in the file (numbers by Nat.succ)
for o,x,y,r in (('add',1,1,1),('mul',1,0,1),('add',0,1,0)):
    f=right_nat(); op(f,'Nat.'+o,1); same(f,ap(f,'Nat.'+o,chain(f,x),chain(f,y)),chain(f,r)); put(f,f'name-{o}-{x}-{y}-is-{r}',f'declined:knows_Nat.{o}_by_name no:mismatch no:def_eq declined:(Nat.{o})',f'Nat.{o} := fun a b => a, and {o} {x} {y} = {r}, true by that definition; the kernel computes another number')
f=right_nat(); op(f,'Nat.add',1); same(f,ap(f,'Nat.add',chain(f,1),chain(f,1)),chain(f,2)); put(f,'name-add-1-1-is-2','no:the_check yes yes declined:(Nat.add)','the same Nat.add, and add 1 1 = 2, which is false by that definition: Lean says yes')
f=right_nat(); op(f,'Nat.foo',1); same(f,ap(f,'Nat.foo',chain(f,1),chain(f,1)),chain(f,1)); put(f,'name-foo-1-1-is-1','yes yes yes yes','control: the same under a name the kernel does not know')
# 2. all fourteen, with the numbers 5 and 3 written as numbers: op 5 3 = 5
for o in 'add sub mul pow gcd mod div land lor xor shiftLeft shiftRight beq ble'.split():
    f=right_nat(); op(f,'Nat.'+o,1); same(f,ap(f,'Nat.'+o,f.nat(5),f.nat(3)),f.nat(5)); put(f,f'name-{o}-5-3-is-5',f'declined:knows_Nat.{o}_by_name '+('no:Bool.false yes' if o in ('beq','ble') else 'no:mismatch no:def_eq')+f' declined:(Nat.{o})',f'Nat.{o} := fun a b => a, and {o} 5 3 = 5'+(' (the kernel answers Bool.false, which this file has not)' if o in ('beq','ble') else ''))
f=right_nat(); op(f,'Nat.foo',1); same(f,ap(f,'Nat.foo',f.nat(5),f.nat(3)),f.nat(5)); put(f,'name-foo-5-3-is-5','yes yes yes yes','control: the same under a name the kernel does not know')
# 3. Nat.succ itself
f=F(); f.enum('Nat',['Nat.a','Nat.b']); n=f.c('Nat'); f.defn('Nat.zero',n,f.c('Nat.a')); f.defn('Nat.succ',f.pi(n,n),f.lam(n,f.c('Nat.b')))
same(f,f.a(f.c('Nat.succ'),chain(f,1)),chain(f,1)); put(f,'name-succ-constant','declined:knows_Nat.zero_by_name no:mismatch no:def_eq no:reserved','Nat.succ := fun n => b, and succ (succ zero) = succ zero; the kernel strips one succ from both sides and compares succ zero with zero')
# 4. names that change nothing in Lean 4.36.0
f=F(); f.enum('Bool',['Bool.false','Bool.true']); b=f.c('Bool'); f.defn('Lean.reduceBool',f.pi(b,b),f.lam(b,f.v(0))); f.defn('c',b,f.c('Bool.true'))
collapse(f,b,f.a(f.c('Lean.reduceBool'),f.c('c')),f.c('c')); put(f,'name-reduceBool','yes yes yes no:compiler-trust','Lean.reduceBool := fun b => b: an ordinary name in the kernel of Lean 4.36.0')
f=F(); P=f.sort('z'); x=f.v(0); f.defn('eagerReduce',f.pi(P,x,f.v(1)),f.lam(P,x,f.v(0)))
f.thm('t',f.pi(P,x,f.v(1)),f.lam(P,x,f.a(f.c('eagerReduce'),f.v(1),f.v(0)))); put(f,'name-eagerReduce','yes yes yes yes','eagerReduce, an identity of the file: the kernel takes it for a hint how to compute, not for another meaning')
# 5. universe levels: imax u v = max (imax u v) v at every value
f=F(); u,v=('p','u'),('p','v'); a=('imax',u,v); f.defn('d',f.sort(('s',a)),f.sort(('max',a,v)),['u','v']); put(f,'level-imax-max','yes no:mismatch yes yes','d.{u,v} : Sort (imax u v + 1) := Sort (max (imax u v) v). The two levels are equal at every value; the kernel compares normal forms that differ')
f=F(); a=('max',u,v); f.defn('d',f.sort(('s',a)),f.sort(('max',v,u)),['u','v']); put(f,'level-max-max','yes yes yes yes','control: max u v and max v u')
def stmt(name,l1,l2,ans,what):  # forall (p : Sort l1 -> Prop) (A : Sort l2), p A -> p A
    f=F(); S1=f.sort(l1); S2=f.sort(l2); D=f.pi(S1,f.sort('z'));
    st=f.pi(D,S2,f.a(f.v(1),f.v(0)),f.a(f.v(2),f.v(1))); pr=f.lam(D,S2,f.a(f.v(1),f.v(0)),f.v(0)); n=f.N('t')
    f.w({'thm':{'all':[n],'levelParams':[f.N('u'),f.N('v')],'name':n,'type':st,'value':pr}}); put(f,name,ans,what)
i_=('imax',u,v)
stmt('stmt-levels',('max',i_,v),i_,'yes no:mismatch yes yes','t.{u,v} : forall (p : Sort (max (imax u v) v) -> Prop) (A : Sort (imax u v)), p A -> p A. Lean refuses the STATEMENT, not a proof of it')
stmt('stmt-levels-control',i_,i_,'yes yes yes yes','control: one level in both places')
# 5b. a structure of the file's own, B.{u} : Type u with pack.{u} : Sort u -> B.{u}, called Bool.true: Lean's kernel takes B.{1} and B.{0} for equal then, by the name (github.com/leanprover/lean4/issues/17202)
def own(B,wrong):
    f=F(); u_,m_=('p','u'),('p','u_1'); Bn,pk,rc=B,B+'.pack',B+'.rec'; o={'isUnsafe':False,'levelParams':[f.N('u')]}
    T=f.sort(('s',u_)); S_=f.sort(u_); b=f.c(Bn,u_); mot=f.pi(b,f.sort(m_)); mn=f.pi(S_,f.a(f.v(1),f.a(f.c(pk,u_),f.v(0)))); pt=f.pi(S_,b)
    rt=f.pi(mot,mn,b,f.a(f.v(2),f.v(0))); rhs=f.lam(mot,mn,S_,f.a(f.v(1),f.v(0))); B_,p_,r_=f.N(Bn),f.N(pk),f.N(rc)
    f.w({'inductive':{'ctors':[{**o,'cidx':0,'induct':B_,'name':p_,'numFields':1,'numParams':0,'type':pt}],
     'recs':[{'all':[B_],'isUnsafe':False,'k':False,'levelParams':[f.N('u_1'),f.N('u')],'name':r_,'numIndices':0,'numMinors':1,'numMotives':1,'numParams':0,'rules':[{'ctor':p_,'nfields':1,'rhs':rhs}],'type':rt}],
     'types':[{**o,'all':[B_],'ctors':[p_],'isRec':False,'isReflexive':False,'name':B_,'numIndices':0,'numNested':0,'numParams':0,'type':T}]}})
    P=f.sort('z'); x0=lambda i: f.T({'proj':{'idx':0,'struct':f.v(i),'typeName':B_}}); b0=f.c(Bn,'z'); v=f.v
    f.thm('S',f.pi(b0,x0(0),x0(1),f.pi(x0(2),P),f.a(v(0),v(2)),f.a(v(1),v(2))),f.lam(b0,x0(0),x0(1),f.pi(x0(2),P),f.a(v(0),v(2)),v(0)))
    if wrong: f.thm('bad',f.pi(P,v(0)),f.a(f.c('S'),f.a(f.c(pk,('s','z')),P),f.pi(P,v(0),v(1)),f.pi(P,v(0)),f.lam(P,v(0)),f.lam(P,v(0),v(0))))
    return f
S_is='S : forall (x : B.{0}) (a b : x.0) (P : x.0 -> Prop), P a -> P b, true because two proofs of one proposition are equal; B is the structure'
put(own('Bool.true',0),'bool-true-S','declined:knows_Bool.true_by_name yes yes no:Bool',S_is+' Bool.true')
put(own('Bool.tru',0),'bool-tru-S','yes yes yes yes','control: '+S_is+' Bool.tru')
put(own('Bool.true',1),'bool-true-bad','no:the_check yes no:def_eq no:Bool','bad : forall p : Prop, p, from S at pack.{1} Prop: LEAN SAYS YES, from an empty environment, without an axiom')
put(own('Bool.tru',1),'bool-tru-bad','no:the_check no:mismatch no:def_eq no:mismatch','control: the same bad with the structure Bool.tru')
# 5c. the records of two constructors change places, the type's list of them, the numbers and the rules stay: D.rec (fun _ => D) a b a is a, by the type's list
for swap in (1,0):
    f=F(); f.enum('D',['D.a','D.b']); d=f.c('D'); f.pi(f.c('D'),f.c('D'))
    if swap:
        k=next(i for i,z in enumerate(f.o) if z.startswith('{"inductive"')); z=json.loads(f.o[k]); z['inductive']['ctors'].reverse(); f.o[k]=json.dumps(z,sort_keys=True,separators=(',',':'),ensure_ascii=False)
    collapse(f,d,f.a(f.c('D.rec',('s','z')),f.lam(d,d),f.c('D.a'),f.c('D.b'),f.c('D.a')),f.c('D.a'))
    put(f,'ctors-swapped' if swap else 'ctors-in-order','yes yes yes yes','D.rec at a gives the first case'+(', the records of the two constructors in the other order than the type names them' if swap else ''))
# 6. what a declaration may be
f=right_nat(); f.thm('t',f.c('Nat'),f.c('Nat.zero')); put(f,'decl-theorem-no-proposition','no:the_check no:no_proposition no:Prop no:proposition','a theorem whose statement is no proposition')
s_=('p','u'); f=F(); f.defn('d',f.pi(f.sort(s_),f.sort(s_)),f.lam(f.sort(s_),f.v(0)),['u','u']); put(f,'decl-level-name-twice','no:the_check no:duplicate no:dupes no:duplicate','a level parameter twice')
f=F(); f.defn('d',f.pi(f.sort(s_),f.sort(s_)),f.lam(f.sort(s_),f.v(0)),[]); put(f,'decl-level-name-unknown','no:the_check no:undefined no:subset no:undeclared','a level parameter that is not declared')
# 7. Quot.lift declared by the file, in a file without the quotient records
f=right_nat(); op(f,'Quot.lift',1); same(f,ap(f,'Quot.lift',chain(f,1),chain(f,0)),chain(f,1)); put(f,'name-quot-lift','yes yes yes no:reserved','Quot.lift := fun a b => a of the file\'s own: the kernel knows the name only beside the quotient records')
# 8a. an occurrence of the type being declared that reduction removes, at another parameter
for q,ans,what in ((1,'declined:the_check no:invalid_occurrence yes no:invalid_occurrence','inductive T (A : Type) | mk : (fun _ : Type => Nat) (T Nat) -> T A. The kernel looks at the text of a constructor: T has to stand at its own parameters'),(0,'yes yes yes yes','control: Nat in the place of T Nat')):
    f=right_nat(); ty=f.sort(('s','z')); n=f.c('Nat'); T_,mk,rc,u_=(f.N(x) for x in ('T','T.mk','T.rec','u')); A_=f.N('A')
    fld=f.a(f.lam(ty,n),f.a(f.c('T'),n) if q else n); TA=lambda i: f.a(f.c('T'),f.v(i))
    mkT=f.pi(ty,fld,TA(1)); mot=f.pi(TA(0),f.sort(('p','u'))); mn=f.pi(fld,f.a(f.v(1),f.a(f.c('T.mk'),f.v(2),f.v(0))))
    rt=f.pi(ty,mot,mn,TA(2),f.a(f.v(2),f.v(0))); rhs=f.lam(ty,mot,mn,fld,f.a(f.v(1),f.v(0))); Tt=f.pi(ty,ty); o={'isUnsafe':False,'levelParams':[]}
    f.w({'inductive':{'ctors':[{**o,'cidx':0,'induct':T_,'name':mk,'numFields':1,'numParams':1,'type':mkT}],'recs':[{'all':[T_],'isUnsafe':False,'k':False,'levelParams':[u_],'name':rc,'numIndices':0,'numMinors':1,'numMotives':1,'numParams':1,'rules':[{'ctor':mk,'nfields':1,'rhs':rhs}],'type':rt}],
     'types':[{**o,'all':[T_],'ctors':[mk],'isRec':bool(q),'isReflexive':False,'name':T_,'numIndices':0,'numNested':0,'numParams':1,'type':Tt}]}}); put(f,'decl-occurrence-'+('erased' if q else 'none'),ans.replace('invalid_occurrence','invalid'),what)
# 8. the size of numbers: Nat.pow 2 (2^32) = Nat.pow 2 (succ (2^32 - 1)), over an export with Lean\'s own Nat.pow
L=Path(sys.argv[2]).read_text(encoding='utf-8').splitlines(); nm={0:''}; top={'in':0,'il':0,'ie':0}; made={}
for z in map(json.loads,L[1:]):
    for k in top:
        if k in z: top[k]=max(top[k],z[k]); 
    if 'in' in z: w=z.get('str') or z.get('num'); nm[z['in']]=(nm[w['pre']]+'.' if w['pre'] else '')+str(w.get('str',w.get('i')))
    if 'ie' in z: made[json.dumps({k:w for k,w in z.items() if k!='ie'},sort_keys=True)]=z['ie']
back={w:k for k,w in nm.items()}; J=lambda d: json.dumps(d,sort_keys=True,separators=(',',':'),ensure_ascii=False)
for size,name,ans,what in ((2**32,'size-pow-4294967296','yes no:Nat.pow yes no:32-bit','2^(2^32) = 2^(succ (2^32 - 1)): the kernel refuses to compute a power with an exponent above 2^32 - 1; the check compares the exponents'),(8,'size-pow-8','yes yes yes yes','control: 2^8 = 2^(succ 7)')):
    M=list(L); m=dict(made); t=top['ie']
    def T(d):
        global t
        k=json.dumps(d,sort_keys=True)
        if k not in m: t+=1; m[k]=t; M.append(J({'ie':t,**d}))
        return m[k]
    def c(n): return T({'const':{'name':back[n],'us':[]}})
    def a_(f,*xs):
        for x in xs: f=T({'app':{'fn':f,'arg':x}})
        return f
    M.append(J({'in':top['in']+1,'str':{'pre':0,'str':'big'}}))
    def b_(k,*ts):
        *ds,e=ts
        for d in reversed(ds): e=T({k:{'binderInfo':'default','name':0,'type':d,'body':e}})
        return e
    pred=b_('forallE',c('Nat'),T({'sort':0})); x=a_(c('Nat.pow'),T({'natVal':'2'}),T({'natVal':str(size)})); y=a_(c('Nat.pow'),T({'natVal':'2'}),a_(c('Nat.succ'),T({'natVal':str(size-1)})))
    st=b_('forallE',pred,a_(T({'bvar':0}),x),a_(T({'bvar':1}),y)); pr=b_('lam',pred,a_(T({'bvar':0}),x),T({'bvar':0})); n=top['in']+1
    M.append(J({'thm':{'all':[n],'levelParams':[],'name':n,'type':st,'value':pr}}))
    (out/(name+'.ndjson')).write_text('\n'.join(M)+'\n',encoding='utf-8'); want.append((name,*told(ans),what))
# 9. the prefix _nested: a type of that name, used by a constructor (recursive-structure.ndjson, its type E renamed)
R=(Path(__file__).resolve().parent/'recursive-structure.ndjson').read_text(encoding='utf-8').splitlines()
for new,ans,what in (('_nested','declined:_nested no:reserved_prefix no:nested_pfx yes','the prefix that the kernel keeps for itself while it adds an inductive type, used by a constructor'),('E2','yes yes yes yes','control: another name')):
    k=[i for i,z in enumerate(R) if z=='{"in":1,"str":{"pre":0,"str":"E"}}']; assert len(k)==1
    (out/f'name-prefix-{new}.ndjson').write_text('\n'.join([*R[:k[0]],R[k[0]].replace('"E"',f'"{new}"'),*R[k[0]+1:]])+'\n',encoding='utf-8'); want.append((f'name-prefix-{new}',*told(ans),what))
(out/'expected.tsv').write_text(''.join('\t'.join(w)+'\n' for w in want),encoding='utf-8')
