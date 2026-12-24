# SPDX-License-Identifier: Apache-2.0
# ruff: noqa: E501, E701, E702, E401, E741  # reason: written densely, for short calls
"""handmade.py 0.1.0 (Apache-2.0 only: `natI` restates the type `Nat` of Lean's own library, Apache-2.0; the rest is ours. 2026-12-24): small export files, written as the exporter writes, term by term. For literal_files.py and kernel_files.py; a module, not a program."""
import json
from pathlib import Path
HDR='{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}'
class F:
    def __init__(s): s.o=[HDR]; s.n={():0}; s.l={'z':0}; s.t={}
    def w(s,d): s.o.append(json.dumps(d,sort_keys=True,separators=(',',':'),ensure_ascii=False))
    def N(s,x):
        p=tuple(x.split('.')) if isinstance(x,str) and x else x
        if not x: return 0
        if p in s.n: return s.n[p]
        q=s.N('.'.join(p[:-1])) if len(p)>1 else 0
        s.n[p]=len(s.n); s.w({'in':s.n[p],'str':{'pre':q,'str':p[-1]}}); return s.n[p]
    def L(s,x):
        if x in s.l: return s.l[x]
        if x[0]=='s': d={'succ':s.L(x[1])}
        elif x[0]=='p': d={'param':s.N(x[1])}
        else: d={x[0]:[s.L(x[1]),s.L(x[2])]}
        s.l[x]=len(s.l); s.w({'il':s.l[x],**d}); return s.l[x]
    def T(s,d):
        k=json.dumps(d,sort_keys=True)
        if k not in s.t: s.t[k]=len(s.t); s.w({'ie':s.t[k],**d})
        return s.t[k]
    def c(s,n,*us): u=[s.L(x) for x in us]; return s.T({'const':{'name':s.N(n),'us':u}})
    def v(s,i): return s.T({'bvar':i})
    def sort(s,l): return s.T({'sort':s.L(l)})
    def a(s,f,*xs):
        for x in xs: f=s.T({'app':{'fn':f,'arg':x}})
        return f
    def b(s,k,t,e): return s.T({k:{'binderInfo':'default','name':s.N('x'),'type':t,'body':e}})
    def pi(s,*ts):
        *d,e=ts
        for t in reversed(d): e=s.b('forallE',t,e)
        return e
    def lam(s,*ts):
        *d,e=ts
        for t in reversed(d): e=s.b('lam',t,e)
        return e
    def nat(s,n): return s.T({'natVal':str(n)})
    def st(s,x): return s.T({'strVal':x})
    def defn(s,n,t,v,ps=()): n_=s.N(n); s.w({'def':{'all':[n_],'hints':'abbrev','levelParams':[s.N(p) for p in ps],'name':n_,'safety':'safe','type':t,'value':v}})
    def thm(s,n,t,v): n_=s.N(n); s.w({'thm':{'all':[n_],'levelParams':[],'name':n_,'type':t,'value':v}})
    def enum(s,I,cs):  # an enumeration type I : Type
        I_=s.N(I); cn=[s.N(c) for c in cs]; u=s.N('u'); r=s.N(I+'.rec')
        ty=s.sort(('s','z')); It=s.c(I); m=s.pi(It,s.sort(('p','u')))
        k=len(cs)
        body=s.pi(It,s.a(s.v(k+1),s.v(0)))
        for i in reversed(range(k)): body=s.pi(s.a(s.v(i),s.c(cs[i])),body)
        rt=s.pi(m,body); rules=[]
        for i in range(k):
            e=s.v(k-1-i)
            for j in reversed(range(k)): e=s.lam(s.a(s.v(j),s.c(cs[j])),e)
            rules.append({'ctor':cn[i],'nfields':0,'rhs':s.lam(m,e)})
        s.w({'inductive':{'ctors':[{'cidx':i,'induct':I_,'isUnsafe':False,'levelParams':[],'name':cn[i],'numFields':0,'numParams':0,'type':It} for i in range(k)],
         'recs':[{'all':[I_],'isUnsafe':False,'k':False,'levelParams':[u],'name':r,'numIndices':0,'numMinors':k,'numMotives':1,'numParams':0,'rules':rules,'type':rt}],
         'types':[{'all':[I_],'ctors':cn,'isRec':False,'isReflexive':False,'isUnsafe':False,'levelParams':[],'name':I_,'numIndices':0,'numNested':0,'numParams':0,'type':ty}]}})
    def natI(s,I='Nat',z='Nat.zero',sc='Nat.succ'):
        I_=s.N(I);z_=s.N(z);c_=s.N(sc);u=s.N('u');r=s.N(I+'.rec')
        ty=s.sort(('s','z'));n=s.c(I);m=s.pi(n,s.sort(('p','u')))
        b0=s.a(s.v(0),s.c(z)); st=s.pi(n,s.a(s.v(2),s.v(0)),s.a(s.v(3),s.a(s.c(sc),s.v(1))))
        rt=s.pi(m,b0,st,n,s.a(s.v(3),s.v(0)))
        r0=s.lam(m,b0,st,s.v(1)); r1=s.lam(m,b0,st,n,s.a(s.v(1),s.v(0),s.a(s.c(I+'.rec',('p','u')),s.v(3),s.v(2),s.v(1),s.v(0))))
        o={'isUnsafe':False,'levelParams':[]}
        s.w({'inductive':{'ctors':[{**o,'cidx':0,'induct':I_,'name':z_,'numFields':0,'numParams':0,'type':n},{**o,'cidx':1,'induct':I_,'name':c_,'numFields':1,'numParams':0,'type':s.pi(n,n)}] if False else [{**o,'cidx':0,'induct':I_,'name':z_,'numFields':0,'numParams':0,'type':n},{**o,'cidx':1,'induct':I_,'name':c_,'numFields':1,'numParams':0,'type':s.t[json.dumps({'forallE':{'binderInfo':'default','name':s.N('x'),'type':n,'body':n}},sort_keys=True)]}],
         'recs':[{'all':[I_],'isUnsafe':False,'k':False,'levelParams':[u],'name':r,'numIndices':0,'numMinors':2,'numMotives':1,'numParams':0,'rules':[{'ctor':z_,'nfields':0,'rhs':r0},{'ctor':c_,'nfields':1,'rhs':r1}],'type':rt}],
         'types':[{**o,'all':[I_],'ctors':[z_,c_],'isRec':True,'isReflexive':False,'name':I_,'numIndices':0,'numNested':0,'numParams':0,'type':ty}]}})
    def put(s,out,name): (Path(out)/(name+'.ndjson')).write_text('\n'.join(s.o)+'\n',encoding='utf-8')
def collapse(f,ty,x,y,name='bad'):
    prop=f.sort('z'); P=f.pi(ty,prop)
    f.thm(name,f.pi(P,f.a(f.v(0),x),f.a(f.v(1),y)),f.lam(P,f.a(f.v(0),x),f.v(0)))
def strs(f,ofNat_const,S='String'):
    f.pi(f.c('Nat'),f.c('Nat')); f.natI('Nat'); n=f.c('Nat')
    f.enum('Char',['Char.c']); ch=f.c('Char'); f.enum('L',['L.a']); l=f.c('L'); ty=f.sort(('s',('p','u')))
    f.defn('List.nil',f.pi(ty,l),f.lam(ty,f.c('L.a')),['u']); f.defn('List.cons',f.pi(ty,ch,l,l),f.lam(ty,ch,l,f.v(0)),['u'])
    f.enum(S,[S+'.c']); f.defn('Char.ofNat',f.pi(n,ch),f.lam(n,f.c('Char.c'))); f.defn('String.ofList',f.pi(l,f.c(S)),f.lam(l,f.c(S+'.c')))
def chain(f,n):  # n by Nat.succ and Nat.zero
    e=f.c('Nat.zero')
    for _ in range(n): e=f.a(f.c('Nat.succ'),e)
    return e
def right_nat():  # a file with Lean's own Nat
    f=F(); f.pi(f.c('Nat'),f.c('Nat')); f.natI('Nat'); return f
