#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
# ruff: noqa: E501, E701, E702, E401, E741  # reason: in the hand of handmade.py, for its functions
"""literal_files.py 0.1.1 (2026-12-24): export files whose numbers or strings are not Lean's, written as the exporter writes.

    python3 -I literal_files.py OUTDIR

In each of A to E the declarations are well typed as they are written out for the check, and Lean's kernel rejects the file:
  A  Nat with one constructor Nat.a, Nat.zero := Nat.a, Nat.succ := fun n => n, and a proof of forall P : Nat -> Prop, P 0 -> P 1
  B  no Nat; Nat.zero and Nat.succ are the constructors of a type Foo, and d : Foo := 7
  C  the right Nat; String.ofList and Char.ofNat are constant functions, and a proof of forall P : String -> Prop, P "a" -> P "b"
  D  no String; d : Foo := "a"
  E  Nat.zero : Type := Prop, and bad : Type := 0
  G  String.ofList alone changed, to a constant function, and everything else Lean's own (from EXPORT, a second argument: an export of Lean's String.ofList and Char.ofNat), and a string. Lean's kernel has nothing against it; but every
     string written out is the same there
Controls: A0 (0 = 1 over the right Nat) is rejected by every checker; B0 (7 over the right Nat) and F (a string over Lean's own constants; needs EXPORT) are right.
"""
import json,sys
from pathlib import Path
sys.dont_write_bytecode=True; sys.path.insert(0,str(Path(__file__).resolve().parent))
out=Path(sys.argv[1]); out.mkdir(parents=True,exist_ok=True)
from handmade import F, collapse, strs
# A: 0 = 1 (Leibniz) with literals; Nat.zero, Nat.succ are definitions
f=F(); f.enum('Nat',['Nat.a']); n=f.c('Nat'); f.defn('Nat.zero',n,f.c('Nat.a')); f.defn('Nat.succ',f.pi(n,n),f.lam(n,f.v(0)))
collapse(f,n,f.nat(0),f.nat(1)); f.put(out,'A-zero-is-one')
# B: literal 7 has type Foo; there is no Nat
f=F(); f.pi(f.c('Foo'),f.c('Foo')); f.natI('Foo'); f.defn('d',f.c('Foo'),f.nat(7)); f.put(out,'B-seven-is-a-Foo')
# B0: control, the same with Nat right
f=F(); f.pi(f.c('Nat'),f.c('Nat')); f.natI('Nat'); f.defn('d',f.c('Nat'),f.nat(7)); f.put(out,'B0-seven-is-a-Nat')
# A0: control, honest Nat, 0 = 1 is refused
f=F(); f.pi(f.c('Nat'),f.c('Nat')); f.natI('Nat'); collapse(f,f.c('Nat'),f.nat(0),f.nat(1)); f.put(out,'A0-zero-is-one-honest-Nat')
# C: "a" = "b"; Char.ofNat constant. honest Nat
f=F(); strs(f,1); collapse(f,f.c('String'),f.st('a'),f.st('b')); f.put(out,'C-a-is-b')
# D: "a" : Foo, there is no String
f=F(); strs(f,1,'Foo'); f.defn('d',f.c('Foo'),f.st('a')); f.put(out,'D-a-is-a-Foo')

# E: a number of type Type
f=F(); t1=f.sort(('s','z')); f.defn('Nat.zero',t1,f.sort('z')); f.defn('bad',t1,f.nat(0)); f.put(out,'E-zero-is-Prop')
# F, G: over Lean's own constants
if len(sys.argv)>2:
    L=Path(sys.argv[2]).read_text(encoding='utf-8').splitlines(); nm={0:''}; mx={'in':0,'ie':0}; cs={}
    for x in map(json.loads,L):
        for k in mx:
            if k in x: mx[k]=max(mx[k],x[k])
        if 'in' in x: v=x.get('str') or x.get('num'); nm[x['in']]=(nm[v['pre']]+'.' if v['pre'] else '')+str(v.get('str',v.get('i')))
        if 'const' in x and not x['const']['us']: cs[nm[x['const']['name']]]=x['ie']
    n,e=mx['in']+1,mx['ie']+1
    J=lambda d: json.dumps(d,sort_keys=True,separators=(',',':'),ensure_ascii=False)
    tail=[J({'in':n,'str':{'pre':0,'str':'aString'}}),J({'ie':e,'strVal':'a\u0101\U0001d538'})]
    back={v:k for k,v in nm.items()}; S=back['String']; s_=cs.get('String')
    if s_ is None: s_=e+1; tail.append(J({'ie':s_,'const':{'name':S,'us':[]}}))
    tail.append(J({'def':{'all':[n],'hints':'abbrev','levelParams':[],'name':n,'safety':'safe','type':s_,'value':e}}))
    (out/'F-a-string.ndjson').write_text('\n'.join(L+tail)+'\n',encoding='utf-8')
    G=[]
    for x in L:
        y=json.loads(x)
        if 'def' in y and nm[y['def']['name']]=='String.ofList':
            # fun (_ : List Char) => String.ofList's own value at the empty list: written with the terms there are
            T=json.loads(next(z for z in L if z.startswith('{') and json.loads(z).get('ie')==y['def']['type']))['forallE']
            nil=[J({'ie':e,'const':{'name':back['List.nil'],'us':[0]}}),J({'ie':e+1,'app':{'fn':e,'arg':cs['Char']}}),J({'ie':e+2,'app':{'fn':y['def']['value'],'arg':e+1}}),
                 J({'ie':e+3,'lam':{'binderInfo':'default','name':T['name'],'type':T['type'],'body':e+2}})]
            G+=nil; y['def']['value']=e+3; x=J(y)
        G.append(x)
    P=['']; m=e+10
    (out/'G-ofList-constant.raw').write_text('\n'.join(G+[t.replace(f'"ie":{e},',f'"ie":{m},').replace(f'"ie":{e+1},',f'"ie":{m+1},').replace(f'"value":{e}}}',f'"value":{m}}}').replace(f'"type":{e+1},',f'"type":{m+1},') for t in tail])+'\n',encoding='utf-8')
