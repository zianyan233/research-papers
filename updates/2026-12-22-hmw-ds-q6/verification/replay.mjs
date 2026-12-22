#!/usr/bin/env node
// SPDX-License-Identifier: LicenseRef-MITNC-1.0
// Copyright (c) 2026 Yuanhongde Wang
//
// Exact finite checks for the conditional DS-product trace note.
// No dependencies. Node.js 18+.
// Use --stock-only for the quick independent integer relaxation.
const cache=new Map(), reports=[];
const store=(k,v)=>cache.set(k,v);
const load=k=>{if(!cache.has(k))throw Error("missing fixture "+k);return cache.get(k);};
const text=x=>reports.push(x);
function run(name,stage){
 reports.length=0;
 stage();
 console.log(JSON.stringify({name,results:reports.map(r=>r&&typeof r==="object"&&!Array.isArray(r)?Object.fromEntries(Object.entries(r).filter(([k])=>!["control","R","example"].includes(k))):r)}));
}
if(!process.argv.includes("--stock-only")){
run("Low cost N12/N13: balanced opposite masks",()=>{
const U=x=>[...new Set(x)], E=[0,1,2],ax=[[0,1],[0,2],[1,2]],masks=[[0,1],[1,2],[2,3],[3,0]];
function kmin(T,n,d){
 const M=[new Uint8Array(36),new Uint8Array(24),new Uint8Array(24)];
 for(const w of T){const x=+w[0],y=+w[1],z=+w[2];M[0][6*y+z]++;M[1][6*x+z]++;M[2][6*x+y]++;}
 for(const w of T){const x=+w[0],y=+w[1],z=+w[2];if(+(M[0][6*y+z]>1)+(M[1][6*x+z]>1)+(M[2][6*x+y]>1)<d)return false;}
 return true;
}
const P=(T,[i,j])=>U(T.map(w=>w[i]+w[j]));
function cyc(T){
 for(;;){if(!T.length)return false;
   const L=Array(8).fill(0),R=Array(8).fill(0);
   for(const e of T)L[+e[0]]++,R[+e[1]]++;
   const Q=T.filter(e=>L[+e[0]]>=2&&R[+e[1]]>=2);
   if(T.length===Q.length)return true;T=Q;}
}
function conn(T){const L=[T[0]],S=new Set(L);for(let i=0;i<L.length;i++)for(const v of T)if(!S.has(v)&&[0,1,2].filter(k=>L[i][k]!==v[k]).length===1){S.add(v);L.push(v);}return L.length===T.length;}
const deficiency=T=>1+E.reduce((s,i)=>s+U(T.map(w=>w[i])).length-1,0)-T.length;
const one=T=>T.length&&ax.every(q=>!cyc(P(T,q)));
const perms=L=>L.length?L.flatMap((v,i)=>perms(L.filter((_,j)=>i!==j)).map(R=>[v,...R])):[[]];
function models(nRows){
 const U0=E.flatMap(a=>E.flatMap(b=>E.map(c=>''+a+b+c))),W=[],X=new Set();
 function rec(at){if(W.length===nRows){
   if(!kmin(W,3,2))return;
   const n=E.map(i=>U(W.map(w=>w[i])).length);
   const p=n.map(k=>perms(Array.from({length:k},(_,i)=>i)));
   const lab=E.map(i=>U(W.map(w=>w[i])).sort());
   let key=null;
   for(const a of p[0])for(const b of p[1])for(const c of p[2]){
     const K=W.map(w=>''+a[lab[0].indexOf(w[0])]+b[lab[1].indexOf(w[1])]+c[lab[2].indexOf(w[2])]).sort().join('');
     if(key===null||K<key)key=K;
   }
   X.add(key);return;
 }
 for(let i=at;i<=U0.length+W.length-nRows;i++){W.push(U0[i]);rec(i+1);W.pop();}
 }
 rec(0);return [...X].map(e=>e.match(/.../g));
}
function split(T){
 const F=[];
 for(let b=1;b<(1<<T.length)-1;b++){
  const A=T.filter((_,j)=>b>>j&1),B=T.filter((_,j)=>!(b>>j&1));
  if(one(A)&&one(B)){
   const V=[A,B],xc=V.reduce((s,T)=>s+U(T.map(w=>w[0])).length-1,0);
   if(xc<=2){
    const L=V.flatMap(T=>U(T.map(w=>w.slice(1))).map(z=>T.filter(w=>w.slice(1)===z).map(w=>+w[0]).sort((a,b)=>a-b)).filter(P=>P.length>=2));
    F.push({V,xc,L,df:deficiency(A)+deficiency(B)});
   }
  }
 }
 return F;
}
function em(a,b,cap){
 const L=[];
 function f(V,z){
  if(V.length===b){L.push(V.slice());return;}
  for(let j=0;j<a;j++)if(!V.includes(j)){V.push(j);f(V,z);V.pop();}
  if(z<cap){V.push(z);f(V,z+1);V.pop();}
 }
 f([],a);return L;
}

const histogram={}, certificates=new Map(),stats=[];
function cbit(w,i){return w[i];}
function scan(V){
 const W=masks.map(([i,j])=>V[i].concat(V[j]));
 let bad=0;
 for(const p of ax){
  const A=W.map(T=>P(T,p));
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)
   if(cyc(A[i].filter(w=>A[j].includes(w)))){
    if(j-i!==2)return null;
    bad|=1<<i;
   }
 }
 if(bad===3)return null;
 const xc=V.reduce((s,T)=>s+U(T.map(w=>w[0])).length-1,0), d=V.reduce((s,T)=>s+deficiency(T),0);
 const L=V.flatMap((T,i)=>U(T.map(w=>w.slice(1))).flatMap(z=>{const x=T.filter(w=>w.slice(1)===z).map(w=>w[0]).sort().join('');return x.length>=2?[[i,x,z]]:[]}));
 return {xc,d,L,bad};
}
function record(V,n,out){
 const k=[out.xc,out.bad,out.d,out.L.length,out.L.map(R=>R[1].length).sort().join('')].join('/');
 if(!histogram[n])histogram[n]={};
 const q=histogram[n][k]??={n:0,example:V};++q.n;
 const id=V.map(T=>T.slice().sort().join(',')).join('/');
 certificates.set(id,{V,...out});
}
const Ws=Object.fromEntries([6,7].map(r=>[r,models(r)]));
const X=Object.fromEntries([6,7].map(r=>[r,Ws[r].map(A=>({A,split:split(A),n:E.map(i=>U(A.map(a=>a[i])).length)}))]));
for(const n of [12,13]){
 let charts=0,tries=0,closed=0,valid=0;const cap=n===12?2:1;
 for(const {A,split:SA,n:a} of X[6])for(const {A:B0,split:SB,n:b} of X[n-6]){
  if(!SA.length||!SB.length)continue;
  for(const x of em(a[0],b[0],4))for(const y of em(a[1],b[1],6))for(const z of em(a[2],b[2],6)){
   const f=w=>''+x[+w[0]]+y[+w[1]]+z[+w[2]],B=B0.map(f);
   if(B.some(w=>A.includes(w)))continue;
   ++charts;
   const S=SB.map(T=>[T.xc,...T.V.map(Q=>Q.map(f))]);
   for(const O of SA)for(const [xc,V3,V4] of S){
    if(O.xc+xc>cap)continue;
    ++tries;
    const [V1,V2]=O.V;
    if(!kmin(V2.concat(V3),4,2)||!kmin(V4.concat(V1),4,2))continue;
    ++closed;
    const V=[V1,V2,V3,V4],out=scan(V);
    if(!out)continue;
    ++valid;record(V,n,out);
   }
  }
 }
 stats.push({n,charts,tries,closed,valid});
}
const R={shapes:[Ws[6].length,Ws[7].length],stats,histogram,count:certificates.size};
text(R);store("fixture-1",R);
store("fixture-2",[...certificates.values()]);

if(JSON.stringify(R.shapes)!=="[13,10]"||R.stats.some(({charts,tries,closed,valid},i)=>charts!==[34116,40251][i]||tries!==[32553408,22640140][i]||closed!==[3468,376][i]||valid!==[2272,160][i]))throw Error("long-mask scope regression");
});

run("Low cost N12/N13: adjacent four-row masks",()=>{
const dims=[4,6,6],axes=[0,1,2],ap=[[0,1],[0,2],[1,2]],pp=[[0,1],[1,2],[2,3],[3,0]], alphabet=dims.map(n=>Array.from({length:n},(_,i)=>i+""));
const all=alphabet[0].flatMap(x=>alphabet[1].flatMap(y=>alphabet[2].map(z=>x+y+z)));
const project=(T,p)=>new Set(T.map(w=>p.map(i=>w[i]).join("")));
const hdist=(a,b)=>axes.reduce((s,i)=>s+(a[i]!==b[i]),0);
const uniq=T=>[...new Set(T)];
function core2(T){
 let T0=[...T];
 while(T0.length){const d=[new Map(),new Map()];for(const w of T0) for(let j=0;j<2;j++) d[j].set(w[j],1+(d[j].get(w[j])||0));
  const T1=T0.filter(w=>d[0].get(w[0])>=2&&d[1].get(w[1])>=2);
  if(T1.length===T0.length)return true;T0=T1;
 }return false;
}
const rank1=T=>ap.every(p=>!core2(project(T,p)));
const deficiency=T=>1+axes.reduce((s,i)=>s+project(T,[i]).size-1,0)-T.length;
const connected=T=>{if(!T.length)return false;const Q=[T[0]],S=new Set(Q);for(let i=0;i<Q.length;i++)for(const w of T)if(!S.has(w)&&hdist(w,Q[i])===1){S.add(w);Q.push(w)}return Q.length===T.length};
const combine=(V)=>pp.map(([i,j])=>V[i].concat(V[j]));
const goodFits=W=>[0,1].filter(g=>ap.every(p=>{const P=W.map(T=>project(T,p));return P.every((A,i)=>P.slice(i+1).every((B,j)=>(j+1===2&&i!==g)||!core2([...A].filter(w=>B.has(w)))));}));
 const noCommon=W=>goodFits(W).length>0;
const box=(a,b,aa,bb)=>["0",aa].flatMap(u=>["0",bb].map(v=>{const w=["0","0","0"];w[a]=u;w[b]=v;return w.join("")}));

const cert=new Map(),histogram={};
for(const n of [12,13]){
 const cap=n===12?2:1;let nodes=0,early=0,valid=0,starts=0;
 for(const [a,b] of ap)for(const [c,d] of ap)
 for(const cc of ([a,b].includes(c)?["1","2"]:["1"]))
 for(const dd of ([a,b].includes(d)?["1","2"]:["1"])){
 const P=box(a,b,"1","1"),Q=box(c,d,cc,dd), C=P.filter(w=>Q.includes(w)), A=P.filter(w=>!Q.includes(w)), B=Q.filter(w=>!P.includes(w));
 if(!A.length||!B.length)continue;
 const fixed=P.concat(B),need=n-fixed.length;
 if(!connected(C)||!connected(A)||!connected(B))throw Error("broken first boxes");
 const seen=new Set();++starts;
 function go(T){
  T.sort();const key=T.join(",");if(seen.has(key))return;seen.add(key);++nodes;
  const V=[C,A,T,B],W=combine(V);
  if(!rank1(T)||!noCommon(W))return;
  const xc=V.reduce((s,R)=>s+Math.max(0,project(R,[0]).size-1),0);
  if(xc>cap)return;
  const choose=(w,i)=>alphabet[i].filter(v=>v!==w[i]).map(v=>w.slice(0,i)+v+w.slice(i+1));
  let D;
  for(const e of [1,2])for(const w of W[e]){
   const other=axes.map(i=>W[e].some(v=>v!==w&&v.slice(0,i)+v.slice(i+1)===w.slice(0,i)+w.slice(i+1)));
   if(other.filter(Boolean).length>=2)continue;
   if(T.length===need)return;
   const cand=uniq(axes.filter(i=>!other[i]).flatMap(i=>choose(w,i))).filter(v=>!fixed.includes(v)&&!T.includes(v));
   if(!D||cand.length<D.length)D=cand;
  }
  if(T.length===need){
   ++valid;const good=goodFits(W),bad=good.length===2?0:(1<<(good[0]^1));
   const d=V.reduce((s,T)=>s+deficiency(T),0),L=V.flatMap((T,i)=>uniq(T.map(w=>w.slice(1))).flatMap(z=>{const x=T.filter(w=>w.slice(1)===z).map(w=>w[0]).sort().join('');return x.length>=2?[[i,x,z]]:[]}));
   const k=[xc,bad,d,L.length,L.map(R=>R[1].length).sort().join('')].join('/');
   const H=histogram[n]??={};const q=H[k]??={n:0,example:V};++q.n;
   const id=V.map(T=>T.slice().sort().join(',')).join('/');
   cert.set(id,{V,xc,d,L,bad});
   return;
  }
  if(D){for(const w of D)go(T.concat(w));return;}
  ++early;
  for(const w of all)if(!fixed.includes(w)&&!T.includes(w)&&W[1].some(v=>hdist(v,w)===1))go(T.concat(w));
 }
 go([]);
 }
 text({n,starts,nodes,early,valid,histogram:histogram[n]||{},recorded:cert.size});
}
store("fixture-3",[...cert.values()]);

if(cert.size!==822||[...cert.values()].some(T=>T.V.flat().length!==12))throw Error("two-box scope regression");
});

run("Narrow N11 and cost-two N12: literal no-reuse",()=>{
const older=[
[["100","001","101"],["000"],["200","010","210"],["011","300","310","311"]],
[["100","010","110"],["000"],["200","001","201"],["011","300","310","311"]]];
const masks=[[0,1],[1,2],[2,3],[3,0]],ax=[0,1,2],AX=[0,1,2,3],pp=AX.flatMap(i=>AX.filter(j=>j>i).map(j=>[i,j]));
const labs=[Array.from({length:10},(_,i)=>String(i)),["0","1"],Array.from({length:9},(_,i)=>String(i+1))];
const project=(T,[a,b])=>new Set(T.map(w=>w[a]+w[b]));
const uniq=T=>[...new Set(T)];
function cyclic(S){let A=[...S];while(A.length){const D=[{},{}];for(const w of A)for(let k=0;k<2;k++)D[k][w[k]]=(D[k][w[k]]||0)+1;const B=A.filter(w=>D[0][w[0]]>=2&&D[1][w[1]]>=2);if(B.length===A.length)return true;A=B;}return false;}
const G=[];
for(const good of [0,1,"both"])for(const broad of [true])for(const [variant,V] of older.entries()){
 const fixed=V.map(P=>P.map(w=>w.slice(0,2)+"0"+w[2]));
 const seed=V.map(P=>P.filter(w=>w[2]==="0"));
 const X=seed.map(P=>uniq(P.map(w=>w[1]))),seen=new Set();let cnt=0,early=0,goal=0,depth={},rank=[];
 const allowed=seed.map((P,i)=>labs[0].flatMap(k=>(broad?["0","1","2","3"]:X[i]).flatMap(x=>labs[2].map(t=>k+x+t))));
 const wordSet=new Set(seed.flat());
 function go(T){
  const key=T.map(P=>P.slice().sort().join(",")).join(";");if(seen.has(key))return;seen.add(key);
  const n=T.flat().length; ++cnt;depth[n]=(depth[n]||0)+1;
  const F=fixed.map((P,i)=>uniq(P.concat(T[i].map(w=>w+"0")))); if(F.some(P=>pp.some(q=>cyclic(project(P,q)))))return;
  const O=masks.map(([i,j])=>F[i].concat(F[j]));
  if(pp.some(q=>{const U=O.map(P=>project(P,q));return U.some((P,i)=>U.slice(i+1).some((R,z)=>(z+1!==2||i===good||good==="both")&&cyclic([...P].filter(w=>R.has(w)))))}))return;
  ++goal;
  const known=new Set(T.flat()), curmax=Math.max(...[...known].map(w=>+w[2]));
  const kmax=Math.max(3,...[...known].map(w=>+w[0]));
  const avail=allowed.map(P=>P.filter(w=>!known.has(w)&&(+w[2])<=curmax+1&&(+w[0])<=kmax+1));
  let min;
  for(const [i,j] of masks){
   const P=T[i].concat(T[j]);
   for(const w of P){
    const availDirs=ax.map(k=>P.some(t=>t!==w&&w.slice(0,k)+w.slice(k+1)===t.slice(0,k)+t.slice(k+1)));
    if(availDirs.filter(Boolean).length>=2)continue;
    const missing=[i,j].flatMap(c=>avail[c].filter(t=>ax.some(k=>!availDirs[k]&&w[k]!==t[k]&&w.slice(0,k)+w.slice(k+1)===t.slice(0,k)+t.slice(k+1))).map(t=>[c,t]));
    if(!min||missing.length<min.length)min=missing;
   }
  }
  if(n===12){if(!min)rank.push(T);return;}
  if(!min){++early;min=avail.flatMap((P,i)=>P.map(w=>[i,w]));}
  for(const [c,w] of min)go(T.map((P,i)=>i===c?P.concat(w):P));
 }
 go(seed);
 G.push({good,broad,variant,cnt,early,goal,depth,pass:rank.length,examples:rank.slice(0,50)});
}
text(G.map(g=>({...g,examples:g.examples.slice(0,3)})));store("fixture-4",G);
if(JSON.stringify(G.map(g=>g.cnt))!=="[619,748,597,770,597,748]"||G.some(g=>g.pass||g.early))throw Error("literal narrow-repeat regression");
});

run("Low cost records and true binary lines",()=>{

const A=[...load("fixture-2"),...load("fixture-3")],U=A=>[...new Set(A)];
if(A.some(({V,xc})=>xc===1||(V.flat().length===13&&xc)))throw Error("incidence-one chart");
const R=A.filter(({xc})=>xc===2);const hist={};let raw=0,eligible=0;
for(const {V,L,bad} of R){
 if(L.length!==2||L[0][1]!==L[1][1]||L[0][1].length!==2)throw Error("actual cost-two line inventory");
 if((L[0][0]-L[1][0])%2===0&&!([1,2].some(j=>U(V.flat().map(w=>w[j])).length===1)))throw Error("opposed lines without frozen coordinate");
 const Ps=V.map(T=>U(T.map(w=>w.slice(1))));
 for(const g of [0,1])if(!(bad>>g&1)){
  const K=U(Ps[g].concat(Ps[g+1])).filter(z=>Ps[g+2].includes(z)||Ps[(g+3)%4].includes(z));
  const BAD=g===0?["03","12"]:["01","23"];
  let sh=0,ok=0;
  for(const i of [1,2])for(const a of U(V.flat().map(w=>w[i]))){
   const T=V.map(R=>R.filter(w=>w[i]===a)),p=T.flatMap((R,i)=>R.length?[i]:[]);
   if(p.length!==2||!BAD.includes(p.join(''))||p.some(i=>T[i].length!==2||T[i][0][0]!==T[i][1][0]))continue;
   const [b,c]=p;
   if(T[b][0][0]===T[c][0][0]||!T[b].every(w=>T[c].some(z=>w.slice(1)===z.slice(1))))continue;
   ++sh;
   const j=3-i;const good=T[b].concat(T[c]).every(w=>V[b].concat(V[c]).some(u=>u[0]===w[0]&&u[i]!==w[i]&&u[j]===w[j]));
   if(good)++ok;
  }
  const k=K.length+":"+sh+":"+ok;(hist[k]??={n:0,V,g,K}).n++;
  raw+=sh;eligible+=ok;
 }
}
if(R.length!==156||hist["0:0:0"].n!==120||hist["2:0:0"].n!==156||raw||eligible)throw Error("p4 cost2 V12 literal strip regression");
text({n:R.length,hist:Object.fromEntries(Object.entries(hist).map(([k,v])=>[k,v.n])),raw,eligible});
store("fixture-5",{n:R.length,hist,raw,eligible});

});

run("Cost-two N12 morphology",()=>{
const src=[...load("fixture-2"),...load("fixture-3")],
 T=[...new Map(src.filter(v=>v.xc===2&&v.d===0&&v.L.length===2&&v.L[0][1].length===2&&v.L[0][1]===v.L[1][1])
 .map(v=>[v.V.map(p=>p.slice().sort().join(",")).join(":"),v])).values()],
 H={};
for(const {V,L,bad} of T)for(const g of [0,1])if(!(bad>>g&1)){
 const G=i=>i===g||i===g+1,d=+[0,1].filter(i=>L[0][2][i]!==L[1][2][i]).length,
  K=[...new Set(V.flat().map(w=>w.slice(1)))].flatMap(z=>{
   const P=V.flatMap((T,i)=>T.filter(w=>w.slice(1)===z).map(w=>[i,w[0]]));
   if(new Set(P.map(([i])=>G(i))).size<2)return [];
   if(P.length===2&&P[0][0]!==P[1][0]&&(P[0][0]-P[1][0]+4)%2&&P[0][1]!==P[1][1])return [2];
   if(P.length===4&&new Set(P.map(q=>q[1])).size===4&&new Set(P.map(q=>q[0])).size===4)return [4];
   throw Error("unclassified true K fibre");
  });
 if(K.join("")==="44"){
  const W=V.flat(),freeze=[1,2].filter(i=>new Set(W.map(w=>w[i])).size===1);
  if(freeze.length!==1)throw Error("full4 q2 requires a unique actual frozen high coordinate");
  const vary=3-freeze[0], keys=[...new Set(W.map(w=>w.slice(1)))].filter(z=>W.filter(w=>w.slice(1)===z).length===4);
  if(keys.length!==2||keys.some(z=>W.filter(w=>w[vary]===z[vary-1]).length!==4)||L[0][2][vary-1]===L[1][2][vary-1])throw Error("real full4 q2 held sections");
 }
 const s=[+ (G(L[0][0])===G(L[1][0])),d,K.length?K.join(""):"0"].join("/");
 H[s]=(H[s]??0)+1;
}
const J={"0/2/0":84,"0/1/44":36,"1/1/44":12,"0/1/0":36,"1/1/22":36,"1/2/22":72};
if(T.length!==156||JSON.stringify(Object.entries(H).sort())!==JSON.stringify(Object.entries(J).sort()))throw Error("q2 classification regression");
store("fixture-6",{H,T});text({N:T.length,H});
});

run("Wide N11: distinct literal lines",()=>{
const I=[0,1,2,3],U=T=>[...new Set(T)],S=[
 [["100","010","110"],["000"],["200","001","201"],["011","300","301","311"]],
 [["100","010","110"],["000"],["200","001","201"],["011","300","310","311"]]
];
const perm=A=>A.length?A.flatMap((v,i)=>perm(A.filter((_,j)=>i!==j)).map(B=>[v,...B])):[[]];
const D=I.flatMap(i=>[1,-1].map(s=>I.map(j=>(i+s*j+4)%4))),P=I.flatMap(i=>I.slice(i+1).map(j=>[i,j])),M=[[0,1],[1,2],[2,3],[3,0]];
function pair(T,i,j){return U(T.map(w=>w[i]+w[j]));}
function cyc(T){
 for(;;){if(!T.length)return false;const A={},B={};for(const e of T){A[e[0]]=(A[e[0]]||0)+1;B[e[1]]=(B[e[1]]||0)+1;}
  const N=T.filter(e=>A[e[0]]>1&&B[e[1]]>1);if(N.length===T.length)return true;T=N;
 }
}
const code=V=>V.map(R=>R.slice().sort().join(",")).join("/");
function lines(V){return V.flatMap((R,i)=>U(R.map(w=>w.slice(1))).flatMap(v=>R.filter(w=>w.slice(1)===v).length===2?[[i,v]]:[]));}
const U0=S.flatMap((V,id)=>[0,1].map(sw=>{
 const R=V.map(P=>P.map(w=>sw?w[0]+w[2]+w[1]:w)),L=lines(R);
 const y=["0","1"].find(y=>L.filter(([p,e])=>e[0]===y).length===2),z=["0","1"].find(z=>L.filter(([p,e])=>e[1]===z).length===2),
 A=R.map(P=>P.filter(w=>w[1]===y));
 return {R,A,y,z,id,sw};
}));
const stat={anchors:0,rank:0,allowed:0,rankSameElbow:0},res=[];
for(const A of U0)for(const B of U0)for(const x of perm(["0","1","2","3"]))for(const z of [["0","1"],["1","0"]])for(const d of D){
 const O=B.A.map((_,i)=>B.A[d[i]].map(w=>x[+w[0]]+z[+w[2]]));
 if(code(O)!==code(A.A.map(R=>R.map(w=>w[0]+w[2]))))continue;++stat.anchors;
 const X=A.R.map(R=>R.map(w=>w[0]+"0"+(w[1]===A.y?"0":"1")+w[2])),
       Y=B.R.map((_,i)=>B.R[d[i]].map(w=>x[+w[0]]+(w[1]===B.y?"0":"1")+"0"+z[+w[2]])),
       V=I.map(i=>U(X[i].concat(Y[i])));
 if(V.some(T=>P.some(([i,j])=>cyc(pair(T,i,j)))))continue;++stat.rank;if(A.z===z[+B.z])++stat.rankSameElbow;
 for(const g of [0,1]){
  const W=M.map(p=>p.flatMap(i=>V[i]));
  if(P.some(([i,j])=>{
   const T=W.map(R=>pair(R,i,j));
   return T.some((R,i)=>T.slice(i+1).some((S,b)=>(b!==1||i===g)&&cyc(R.filter(v=>S.includes(v)))));
  }))continue;
  ++stat.allowed;
  const k=Q=>{const M0=U(M[g].flatMap(i=>Q[i]).map(w=>w.slice(1))),M2=U(M[g+2].flatMap(i=>Q[i]).map(w=>w.slice(1)));return M0.filter(v=>M2.includes(v));};
  res.push({A:[A.id,A.sw],B:[B.id,B.sw],g,x,z,d,elbowA:A.z,elbowB:z[+B.z],equal:A.z===z[+B.z],KA:k(X),KB:k(Y),X,Y});
 }
}
text({stat,allowedSameElbow:res.filter(x=>x.equal).length});store("fixture-7",stat);store("fixture-8",res);

if(stat.anchors!==12||stat.rank!==4||stat.rankSameElbow)throw Error("matched elbows");

let degree=0, bad=[];for(const R of res){
 const X=R.X,Y=R.Y,V=I.map(i=>U(X[i].concat(Y[i]))),I0=V.map(P=>P.filter(w=>w[1]==="0"&&w[2]==="0"));
 let min=4;for(const [p,q] of M){const H=V[p].concat(V[q]);for(const w of I0[p].concat(I0[q])){
  const d=I.filter(i=>H.some(v=>v[i]!==w[i]&&I.every(j=>j===i||v[j]===w[j]))).length;
  min=Math.min(min,d);
 }}
 if(min>=3)++degree;bad.push(min);
}
if(res.length!==4||degree)throw Error("shared complete terminal W/W");text({degree,bad});
});

run("Wide pane transport bound",()=>{
const I=[0,1,2,3],P=I.flatMap(i=>I.slice(i+1).map(j=>[i,j])),M=I.map(i=>[i,(i+1)%4]),U=A=>[...new Set(A)];
const W=[
 [["100","010","110"],["000"],["200","001","201"],["011","300","301","311"]],
 [["100","010","110"],["000"],["200","001","201"],["011","300","310","311"]]
];
const perm=A=>A.length?A.flatMap((x,i)=>perm(A.filter((_,j)=>i!==j)).map(y=>[x,...y])):[[]];
const dihed=I.flatMap(i=>[1,3].map(s=>I.map(j=>(i+s*j)%4))),PX=perm(I);
const at=(V,j,z)=>V.map(T=>T.filter(w=>Number(w[j])===z));
const count=V=>V.flat().length,sig=V=>V.map(T=>T.slice().sort().join(",")).join("/");
function bin(V){return V.flatMap((T,p)=>U(T.map(w=>w.slice(1))).map(t=>[p,t,T.filter(w=>w.slice(1)===t)]).filter(t=>t[2].length>=2));}
function strictW(V){
 const F=V.flat(),out=[];
 for(const e of U(F.map(w=>w.slice(1)))){
  const G=V.map(T=>T.filter(w=>w.slice(1)===e));
  if(G.every(a=>a.length===1)&&U(G.flat().map(w=>w[0])).length===4)out.push(e);
 }
 return out;
}
function shape(id,swap,p,x,a,b,c,dir){
 const V=W[id].map(T=>T.map(w=>{
  const z=swap?[Number(w[2]),Number(w[1])]:[Number(w[1]),Number(w[2])];
  return x[Number(w[0])]+(dir===1?""+a+b[z[0]]:""+b[z[0]]+a)+c[z[1]];
 }));
 return p.map(i=>V[i]);
}
function forest(A){
 let T=U(A);
 for(;;){
  if(!T.length)return true;
  const f=[{},{}];for(const e of T)for(const s of [0,1])f[s][e[s]]=(f[s][e[s]]??0)+1;
  const R=T.filter(e=>f[0][e[0]]>=2&&f[1][e[1]]>=2);
  if(R.length===T.length)return false;T=R;
 }
}
const pair=(R,a,b)=>U(R.map(w=>w[a]+w[b]));
function raw(V){return V.every(T=>P.every(([i,j])=>forest(pair(T,i,j))));}
function actual(V,g){
 const A=M.map(J=>J.flatMap(p=>V[p]));
 return P.every(([i,j])=>{
  const T=A.map(R=>pair(R,i,j));
  return P.every(([a,b])=>(b-a===2&&a!==g)||forest(T[a].filter(v=>T[b].includes(v))));
 });
}
function mind(V,scope,axes,k){
 return M.every(J=>{
  const A=J.flatMap(p=>V[p]),B=J.flatMap(p=>scope[p]);
  return B.every(w=>axes.filter(j=>A.some(v=>v[j]!==w[j]&&I.every(i=>i===j||v[i]===w[i]))).length>=k);
 });
}
function maps(n){
 const out=[];
 for(let a=0;a<=n;a++)for(let b=0;b<=n+Number(a===n);b++)if(a!==b)out.push([a,b]);
 return out;
}
function merge(V,U1){return V.map((T,p)=>U(T.concat(U1[p])));}

const stats={},pos=[];
function rec(O,q,k1,key){
 const L=O.flatMap((T,p)=>T.map(w=>[p,+w[0],+w[2]])),n=L.length,nb=U(L.map(w=>w[2])).length,H=stats[key]??=[0,0,0,0,0];
 const old=I.map(p=>[U(L.filter(u=>u[0]===p).map(u=>u[1])),U(L.filter(u=>u[0]===p).map(u=>u[2]))]);
 function partition(T){
  ++H[0];if(T.length!==n+q)throw Error("literal outside count");
  const groups=[];
  function compatible(a,F){
   if(F.some(b=>a[1]===b[1]&&a[2]===b[2]))return false;
   const [p,x,y]=a;
   return F.every(([r,u,v])=>r!==p||
    !(x!==u&&old[p][0].includes(x)&&old[p][0].includes(u)||
      y!==v&&old[p][1].includes(y)&&old[p][1].includes(v)));
  }
  function go(i){
   if(i===T.length){
    if(groups.some(G=>G.length<2))return;++H[1];
    for(const G of groups)for(let j=0;j<G.length;j++){
     const [p,x,b]=G[j];
     for(const m of M.filter(X=>X.includes(p))){
      if(!G.some((u,k)=>j!==k&&m.includes(u[0])&&Number(u[1]===x)+Number(u[2]===b)===1))return;
     }
    }++H[2];
    const V=O.map(T=>T.slice());
    for(let j=0;j<groups.length;j++)
     for(const [p,x,b] of groups[j])V[p].push(""+x+(j+1)+b+"0");
    if(!V.every(T=>T.length===I.slice(0,3).reduce((s,i)=>s+U(T.map(w=>w[i])).length,0)-2))return;
    if(!raw(V))return;++H[3];
    if(!mind(V,V,I.slice(0,3),2))return;++H[4];
    if(pos.length<4)pos.push({key,V,O});
    return;
   }
   const r=T[i];
   for(const G of groups)if(compatible(r,G)){G.push(r);go(i+1);G.pop();}
   if(groups.length<Math.floor(T.length/2)){groups.push([r]);go(i+1);groups.pop();}
  }go(0);
 }
 const all=(T,i,f)=>{
   if(!i){partition(T);return;}
   for(const p of I)for(const x of k1?old[p][0]:I)for(let b=0;b<=f;b++)all(T.concat([[p,x,b]]),i-1,f+Number(b===f));
 };
 all(L,q,nb);
 if(q===1&&!k1){
  for(let j=0;j<L.length;j++){
   const [p,x,b]=L[j],T=L.filter((_,i)=>i!==j).concat([[(p+1)%4,x,b],[(p+3)%4,x,b]]);
   partition(T);
  }
 }
}
for(const id of [0,1])for(const s of [0,1]){
 const V=shape(id,s,I,I,0,[0,1],[0,1],1),
   O=at(V,3,0),n=count(O),D=I.map(p=>new Set());
 for(let p=0;p<4;p++)for(const w of O[p])for(const m of M.filter(T=>T.includes(p))){
   const T=m.flatMap(i=>V[i]),K=I.filter(j=>T.some(u=>u[j]!==w[j]&&I.every(k=>k===j||u[k]===w[k]))).length;
   if(K===2)D[p].add(w+"_"+m[0]);
 }
 if(n===6&&D.some((S,p)=>S.size!==2*O[p].length))throw Error("genuine six-pane both-mask discrepancy");
 if(n===6){rec(O,0,false,"6/12/full");rec(O,1,false,"6/13/full");rec(O,2,true,"6/14/cost1");}
 else {
   for(let p=0;p<4;p++)for(const w of O[p]){
    const r=bin(O)[0],variable=r[0],
      pal=O.flatMap((T,i)=>T.some(v=>v[0]===w[0])?[i]:[]),
      more=V[p].filter(v=>v[0]===w[0]);
    if(!D[p].size||!D[p].has(w+"_"+M.find(T=>T.includes(p))[0])&&!M.some(m=>D[p].has(w+"_"+m[0])))throw Error("missing genuine seven-pane request");
    if(pal.length>1&&D[p].size!==2*O[p].length)throw Error("two-state seven same-palette pin");
   }
   rec(O,0,true,"7/14/cost1");rec(O,1,true,"7/15/cost1");
 }
}
if(Object.values(stats).some(r=>r[4])||pos.length)throw Error(JSON.stringify({stats,pos}));
const wanted={"6/12/full":[2,12,0,0,0],"6/13/full":[108,3168,0,0,0],"6/14/cost1":[500,45396,8,4,0],"7/14/cost1":[2,60,0,0,0],"7/15/cost1":[30,3060,0,0,0]};
if(JSON.stringify(stats)!==JSON.stringify(wanted))throw Error("actual W receiver certificate");
text(stats);store("fixture-9",{stats,pos});
});

run("N12 incidence three or four with total defect at most one: opposite masks",()=>{
const U=x=>[...new Set(x)], E=[0,1,2],ax=[[0,1],[0,2],[1,2]],masks=[[0,1],[1,2],[2,3],[3,0]];
function kmin(T,n,d){
 const M=[new Uint8Array(36),new Uint8Array(24),new Uint8Array(24)];
 for(const w of T){const x=+w[0],y=+w[1],z=+w[2];M[0][6*y+z]++;M[1][6*x+z]++;M[2][6*x+y]++;}
 for(const w of T){const x=+w[0],y=+w[1],z=+w[2];if(+(M[0][6*y+z]>1)+(M[1][6*x+z]>1)+(M[2][6*x+y]>1)<d)return false;}
 return true;
}
const P=(T,[i,j])=>U(T.map(w=>w[i]+w[j]));
function cyc(T){
 for(;;){if(!T.length)return false;
   const L=Array(8).fill(0),R=Array(8).fill(0);
   for(const e of T)L[+e[0]]++,R[+e[1]]++;
   const Q=T.filter(e=>L[+e[0]]>=2&&R[+e[1]]>=2);
   if(T.length===Q.length)return true;T=Q;}
}
function conn(T){const L=[T[0]],S=new Set(L);for(let i=0;i<L.length;i++)for(const v of T)if(!S.has(v)&&[0,1,2].filter(k=>L[i][k]!==v[k]).length===1){S.add(v);L.push(v);}return L.length===T.length;}
const deficiency=T=>1+E.reduce((s,i)=>s+U(T.map(w=>w[i])).length-1,0)-T.length;
const one=T=>T.length&&ax.every(q=>!cyc(P(T,q)));
const perms=L=>L.length?L.flatMap((v,i)=>perms(L.filter((_,j)=>i!==j)).map(R=>[v,...R])):[[]];
function models(nRows){
 const U0=E.flatMap(a=>E.flatMap(b=>E.map(c=>''+a+b+c))),W=[],X=new Set();
 function rec(at){if(W.length===nRows){
   if(!kmin(W,3,2))return;
   const n=E.map(i=>U(W.map(w=>w[i])).length);
   const p=n.map(k=>perms(Array.from({length:k},(_,i)=>i)));
   const lab=E.map(i=>U(W.map(w=>w[i])).sort());
   let key=null;
   for(const a of p[0])for(const b of p[1])for(const c of p[2]){
     const K=W.map(w=>''+a[lab[0].indexOf(w[0])]+b[lab[1].indexOf(w[1])]+c[lab[2].indexOf(w[2])]).sort().join('');
     if(key===null||K<key)key=K;
   }
   X.add(key);return;
 }
 for(let i=at;i<=U0.length+W.length-nRows;i++){W.push(U0[i]);rec(i+1);W.pop();}
 }
 rec(0);return [...X].map(e=>e.match(/.../g));
}
function split(T){
 const F=[];
 for(let b=1;b<(1<<T.length)-1;b++){
  const A=T.filter((_,j)=>b>>j&1),B=T.filter((_,j)=>!(b>>j&1));
  if(one(A)&&one(B)){
   const V=[A,B],xc=V.reduce((s,T)=>s+U(T.map(w=>w[0])).length-1,0);
   if(xc<=4&&deficiency(A)+deficiency(B)<=1){
    const L=V.flatMap(T=>U(T.map(w=>w.slice(1))).map(z=>T.filter(w=>w.slice(1)===z).map(w=>+w[0]).sort((a,b)=>a-b)).filter(P=>P.length>=2));
    F.push({V,xc,L,df:deficiency(A)+deficiency(B)});
   }
  }
 }
 return F;
}
function em(a,b,cap){
 const L=[];
 function f(V,z){
  if(V.length===b){L.push(V.slice());return;}
  for(let j=0;j<a;j++)if(!V.includes(j)){V.push(j);f(V,z);V.pop();}
  if(z<cap){V.push(z);f(V,z+1);V.pop();}
 }
 f([],a);return L;
}

const histogram={}, certificates=new Map(),stats=[];
function cbit(w,i){return w[i];}
function scan(V){
 const W=masks.map(([i,j])=>V[i].concat(V[j]));
 let bad=0;
 for(const p of ax){
  const A=W.map(T=>P(T,p));
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)
   if(cyc(A[i].filter(w=>A[j].includes(w)))){
    if(j-i!==2)return null;
    bad|=1<<i;
   }
 }
 if(bad===3)return null;
 const xc=V.reduce((s,T)=>s+U(T.map(w=>w[0])).length-1,0), d=V.reduce((s,T)=>s+deficiency(T),0);
 const L=V.flatMap((T,i)=>U(T.map(w=>w.slice(1))).flatMap(z=>{const x=T.filter(w=>w.slice(1)===z).map(w=>w[0]).sort().join('');return x.length>=2?[[i,x,z]]:[]}));
 return {xc,d,L,bad};
}
function record(V,n,out){
 const k=[out.xc,out.bad,out.d,out.L.length,out.L.map(R=>R[1].length).sort().join('')].join('/');
 if(!histogram[n])histogram[n]={};
 const q=histogram[n][k]??={n:0,example:V};++q.n;
 const id=V.map(T=>T.slice().sort().join(',')).join('/');
 certificates.set(id,{V,...out});
}
const Ws=Object.fromEntries([6,7].map(r=>[r,models(r)]));
const X=Object.fromEntries([6,7].map(r=>[r,Ws[r].map(A=>({A,split:split(A),n:E.map(i=>U(A.map(a=>a[i])).length)}))]));
for(const n of [12]){
 let charts=0,tries=0,closed=0,valid=0;const cap=4;
 for(const {A,split:SA,n:a} of X[6])for(const {A:B0,split:SB,n:b} of X[n-6]){
  if(!SA.length||!SB.length)continue;
  for(const x of em(a[0],b[0],4))for(const y of em(a[1],b[1],6))for(const z of em(a[2],b[2],6)){
   const f=w=>''+x[+w[0]]+y[+w[1]]+z[+w[2]],B=B0.map(f);
   if(B.some(w=>A.includes(w)))continue;
   ++charts;
   const S=SB.map(T=>[T.xc,...T.V.map(Q=>Q.map(f))]);
   for(const O of SA)for(const [xc,V3,V4] of S){
    if(![3,4].includes(O.xc+xc))continue;
    ++tries;
    const [V1,V2]=O.V;
    if(!kmin(V2.concat(V3),4,2)||!kmin(V4.concat(V1),4,2))continue;
    ++closed;
    const V=[V1,V2,V3,V4],out=scan(V);
    if(!out)continue;
    ++valid;if([3,4].includes(out.xc)&&out.d<=1)record(V,n,out);
   }
  }
 }
 stats.push({n,charts,tries,closed,valid});
}
const R={shapes:[Ws[6].length,Ws[7].length],stats,histogram,count:certificates.size};
text({stats,count:certificates.size});store("fixture-10",R);
store("fixture-11",[...certificates.values()]);
});

run("N12 incidence three or four with total defect at most one: adjacent boxes",()=>{
const Pairs=[[0,1],[0,2],[1,2]],X=[0,1,2],x=Array.from({length:144},(_,i)=>[i/36|0,(i%36)/6|0,i%6]),
  enc=(x,y,z)=>36*x+6*y+z,
  line=x.map(([a,b,c])=>[b*6+c,a*6+c,a*6+b]),
  masks=x.map(t=>Pairs.map(([j,k])=>6*t[j]+t[k])),
  neigh=x.map(T=>X.map(i=>Array.from({length:i===0?4:6},(_,a)=>a).filter(a=>a!==T[i]).map(a=>enc(...T.map((w,j)=>i===j?a:w))))),
  dx=T=>new Set(T.map(w=>x[w][0])).size, U=T=>[...new Set(T)], strs=T=>T.map(w=>x[w].join(""));
const L0=()=>new Uint8Array(36),F0=()=>[L0(),L0(),L0()], B0=()=>[0,0,0,0,0,0];
function addL(l,w,v){for(const j of X)l[j][line[w][j]]+=v;}
function bset(T){
 const R=B0();for(const w of T)for(const j of X){const p=masks[w][j];R[2*j+(p>=32?1:0)]|=1<<(p%32);}return R;
}
const bUnion=(B,C)=>B.map((q,i)=>q|C[i]);
function cyc(a,b){
 const r=[0,1,2,3,4,5,6,7,8,9,10,11],rep=x=>{while(r[x]!==x)x=r[x];return x;};
 while(a){const p=31-Math.clz32(a&-a),x=rep(p/6|0),y=rep(6+p%6);if(x===y)return true;r[x]=y;a&=a-1;}
 while(b){const p=63-Math.clz32(b&-b),x=rep(p/6|0),y=rep(6+p%6);if(x===y)return true;r[x]=y;b&=b-1;}
 return false;
}
const one=Q=>X.every(j=>!cyc(Q[2*j],Q[2*j+1]));
const inter=(Q,R,j)=>cyc(Q[2*j]&R[2*j],Q[2*j+1]&R[2*j+1]);
function good(V){
 let g=3;
 for(const j of X){
  if(inter(V[0],V[1],j)||inter(V[1],V[2],j)||inter(V[2],V[3],j)||inter(V[3],V[0],j))return 0;
  if(inter(V[0],V[2],j))g&=2;if(inter(V[1],V[3],j))g&=1;
  if(!g)return 0;
 }
 return g;
}
function df(T){const R=X.map(i=>U(T.map(w=>x[w][i])).length);return R[0]+R[1]+R[2]-2-T.length;}
function box(i,j,p,q){const R=[];for(const a of [0,p])for(const b of [0,q]){const v=[0,0,0];v[i]=a;v[j]=b;R.push(enc(...v));}return R;}
const data=new Map(),stats={starts:0,seen:0,raw:0,good:0,closed:0,early:0};
for(const [i,j] of Pairs)for(const [k,l] of Pairs)
for(const p of ([i,j].includes(k)?[1,2]:[1]))for(const q of ([i,j].includes(l)?[1,2]:[1])){
 const A0=box(i,j,1,1),B0b=box(k,l,p,q),C=A0.filter(w=>B0b.includes(w)),A=A0.filter(w=>!B0b.includes(w)),B=B0b.filter(w=>!A0.includes(w));
 if(!A.length||!B.length)continue;
 const fixedD=[C,A,B].reduce((d,T)=>d+df(T),0);if(fixedD>1)continue;
 const base=dx(C)+dx(A)+dx(B)-3, bigs=[A0.concat(B),A,B],need=12-bigs[0].length;
 const seen=new Set(),taken=new Uint8Array(144);for(const w of bigs[0])taken[w]=1;
 const dir=[F0(),F0()];for(const [g,T] of [A,B].entries())for(const w of T)addL(dir[g],w,1);
 const fixed=[bset(A0),bset(A),bset(B),bset(B0b)],T=[],UX=new Uint8Array(4);let totX=0;
 ++stats.starts;
 function go(mask){
  const key=T.slice().sort((a,b)=>a-b).join(",");
  if(seen.has(key))return;seen.add(key);++stats.seen;
  if(!one(mask))return;++stats.raw;
  const G=good([fixed[0],bUnion(fixed[1],mask),bUnion(fixed[2],mask),fixed[3]]);if(!G)return;++stats.good;
  let sel;
  for(let j=0;j<2;j++)for(const W of [bigs[j+1],T])for(const w of W){
   const D=X.filter(i=>dir[j][i][line[w][i]]===1);
   if(D.length<2)continue;
   if(T.length===need)return;
   const R=U(D.flatMap(i=>neigh[w][i])).filter(a=>!taken[a]&&(base+Math.max(0,totX+(!UX[x[a][0]]?1:0)-1)<=4));
   if(!sel||R.length<sel.length)sel=R;
  }
  if(T.length===need){
   if(![3,4].includes(base+totX-1)||fixedD+df(T)>1)return;
   ++stats.closed;
   const V=[C,A,T,B].map(strs),Lc=V.flatMap((P,i)=>U(P.map(w=>w.slice(1))).flatMap(z=>{
    const S=P.filter(w=>w.slice(1)===z).map(w=>w[0]).sort().join("");return S.length>=2?[[i,S,z]]:[];
   }));
   const R={V,xc:base+totX-1,d:fixedD+df(T),L:Lc,bad:(3^G)};
   data.set(V.map(P=>P.slice().sort().join(",")).join("/"),R);return;
  }
  if(!sel){++stats.early;sel=U([A,T].flat().flatMap(w=>neigh[w].flat())).filter(v=>!taken[v]);}
  for(const w of sel){
   const a=x[w][0];if(!UX[a]&&base+totX>4)continue;
   if(!UX[a]++)++totX;T.push(w);taken[w]=1;for(const l of dir)addL(l,w,1);
   const M=mask.slice();for(const j of X){const p=masks[w][j];M[2*j+(p>=32?1:0)]|=1<<(p%32);}
   go(M);
   for(const l of dir)addL(l,w,-1);taken[w]=0;T.pop();if(!--UX[a])--totX;
  }
 }
 go(B0());
}
text({stats,count:data.size,example:[...data.values()][0]});store("fixture-12",[...data.values()]);
});

run("N12 actual widened output audit",()=>{
const A=load("fixture-11"),B=load("fixture-12"),C=A.concat(B);
  if(A.length!==328||B.length!==80||C.some(p=>p.d!==0)||C.filter(p=>p.xc===3).length!==40||C.filter(p=>p.xc===4).length!==368)throw Error("defect 0/1 widened atlas");
  text({opposite:A.length,adjacent:B.length,defectZero:C.length,incidenceThree:40,incidenceFour:368});
});

run("N12 cost-three double pane: first source order",()=>{
const I=[0,1,2,3],P=I.flatMap(i=>I.slice(i+1).map(j=>[i,j])),M=I.map(i=>[i,(i+1)%4]),U=A=>[...new Set(A)];
const W=[
 [["100","010","110"],["000"],["200","001","201"],["011","300","301","311"]],
 [["100","010","110"],["000"],["200","001","201"],["011","300","310","311"]]
];
const perm=A=>A.length?A.flatMap((x,i)=>perm(A.filter((_,j)=>i!==j)).map(y=>[x,...y])):[[]];
const dihed=I.flatMap(i=>[1,3].map(s=>I.map(j=>(i+s*j)%4))),PX=perm(I);
const at=(V,j,z)=>V.map(T=>T.filter(w=>Number(w[j])===z));
const count=V=>V.flat().length,sig=V=>V.map(T=>T.slice().sort().join(",")).join("/");
function bin(V){return V.flatMap((T,p)=>U(T.map(w=>w.slice(1))).map(t=>[p,t,T.filter(w=>w.slice(1)===t)]).filter(t=>t[2].length>=2));}
function strictW(V){
 const F=V.flat(),out=[];
 for(const e of U(F.map(w=>w.slice(1)))){
  const G=V.map(T=>T.filter(w=>w.slice(1)===e));
  if(G.every(a=>a.length===1)&&U(G.flat().map(w=>w[0])).length===4)out.push(e);
 }
 return out;
}
function shape(id,swap,p,x,a,b,c,dir){
 const V=W[id].map(T=>T.map(w=>{
  const z=swap?[Number(w[2]),Number(w[1])]:[Number(w[1]),Number(w[2])];
  return x[Number(w[0])]+(dir===1?""+a+b[z[0]]:""+b[z[0]]+a)+c[z[1]];
 }));
 return p.map(i=>V[i]);
}
function forest(A){
 let T=U(A);
 for(;;){
  if(!T.length)return true;
  const f=[{},{}];for(const e of T)for(const s of [0,1])f[s][e[s]]=(f[s][e[s]]??0)+1;
  const R=T.filter(e=>f[0][e[0]]>=2&&f[1][e[1]]>=2);
  if(R.length===T.length)return false;T=R;
 }
}
const pair=(R,a,b)=>U(R.map(w=>w[a]+w[b]));
function raw(V){return V.every(T=>P.every(([i,j])=>forest(pair(T,i,j))));}
function actual(V,g){
 const A=M.map(J=>J.flatMap(p=>V[p]));
 return P.every(([i,j])=>{
  const T=A.map(R=>pair(R,i,j));
  return P.every(([a,b])=>(b-a===2&&a!==g)||forest(T[a].filter(v=>T[b].includes(v))));
 });
}
function mind(V,scope,axes,k){
 return M.every(J=>{
  const A=J.flatMap(p=>V[p]),B=J.flatMap(p=>scope[p]);
  return B.every(w=>axes.filter(j=>A.some(v=>v[j]!==w[j]&&I.every(i=>i===j||v[i]===w[i]))).length>=k);
 });
}
function maps(n){
 const out=[];
 for(let a=0;a<=n;a++)for(let b=0;b<=n+Number(a===n);b++)if(a!==b)out.push([a,b]);
 return out;
}
function merge(V,U1){return V.map((T,p)=>U(T.concat(U1[p])));}

const rawAtlas=[...load("fixture-11"),...load("fixture-12")],AZ=new Map();
for(const z of rawAtlas)if(z.xc===3)for(const sw of [0,1]){
 const W=z.V.map(T=>T.map(w=>sw?w[0]+w[2]+w[1]+"0":w+"0"));
 for(const g of [0,1])if(!(z.bad>>g&1))AZ.set(g+"/"+sig(W),{g,W});
}
const C=[0,0,0,0,0,0,0,0,0],quadHist={},positives=[];let candidates=0,trials=0;
for(const {g,W:V} of AZ.values()){
 ++C[0];const A=U(V.flat().map(w=>Number(w[1]))),out=[];
 for(const r of A){
  const T=at(V,1,r),n=count(T),b=U(T.flat().map(w=>Number(w[2]))),q=bin(T);
  if((n!==4&&n!==5)||b.length!==2||q.length!==2||new Set(q.map(([_,__,J])=>J.map(w=>w[0]).sort().join(""))).size!==2)continue;
  ++candidates;const F=new Map();
  for(const sw of [0,1])for(const id of [0,1])for(const p of dihed)for(const x of PX)for(const B of [b,b.slice().reverse()]){
   ++trials;const R=shape(id,sw,p,x,r,B,[1,0],1);
   if(sig(at(R,3,0))!==sig(T))continue;++C[1];
   const Z=merge(R,V);
   if(!raw(Z))continue;++C[2];
   if(!actual(Z,g))continue;++C[3];
   if(!mind(Z,T,I,3))continue;++C[4];
   F.set(sig(R),{R,T,n});
  }
  if(F.size){out.push([...F.values()]);if(positives.length<4)positives.push({g,V,T,F:[...F.values()]});}
 }
 for(let i=0;i<out.length;i++)for(let j=i+1;j<out.length;j++)
 for(const {R:Ra,T:Ta,n:na} of out[i])for(const {R:Rb,T:Tb,n:nb} of out[j]){
  ++C[5];const Y=merge(merge(Ra,Rb),V);
  if(!raw(Y))continue;++C[6];
  if(!actual(Y,g))continue;++C[7];
  ++C[8];const h=na+"/"+nb;quadHist[h]=(quadHist[h]??0)+1;
  if(positives.length<6)positives.push({g,V,Ra,Rb});
 }
}

if(C.join()!=="80,64,32,16,0,0,0,0,0"||candidates!==40||positives.length)throw Error("exact actual k3 double first receipt");
text({C,candidates,trials,quadHist,positives});store("fixture-13",{C,candidates,trials,quadHist,positives});
});

run("N12 cost-three double pane: second source order",()=>{
const I=[0,1,2,3],J=I.slice(0,3),U=A=>[...new Set(A)],mask=I.map(i=>[i,(i+1)%4]),
  Q=I.flatMap(i=>I.slice(i+1).map(j=>[i,j])),perm=A=>A.length?A.flatMap((a,i)=>perm(A.filter((_,j)=>i!==j)).map(b=>[a,...b])):[[]],
  D=I.flatMap(i=>[1,3].map(t=>I.map(j=>(i+t*j)%4)));
const RAW=[
 [[100,10,110],[0],[200,1,201],[11,300,301,311]],
 [[100,10,110],[0],[200,1,201],[11,300,310,311]]
].map(V=>V.map(T=>T.map(n=>[Math.floor(n/100),Math.floor(n/10)%10,n%10])));
const enc=a=>a.reduce((a,b)=>8*a+b,0),sig=V=>V.map(T=>T.map(enc).sort((a,b)=>a-b).join(",")).join("/");
const at=(V,i,a)=>V.map(T=>T.filter(w=>w[i]===a)),count=V=>V.flat().length;
const labs=(T,j)=>U(T.flat().map(w=>w[j])).sort((a,b)=>a-b);
function forest(E){
 const rx=Array.from({length:16},(_,i)=>i);
 function f(k){while(rx[k]!==k)k=rx[k];return k;}
 for(const q of E){const a=f(q>>3),b=f(8+(q&7));if(a===b)return false;rx[a]=b;}
 return true;
}
function pair(T,i,j){return U(T.map(w=>w[i]*8+w[j]));}
const raw=V=>V.every(T=>Q.every(([i,j])=>forest(pair(T,i,j))));
const proper=(V,g)=>Q.every(([i,j])=>{
 const P=mask.map(H=>pair(H.flatMap(p=>V[p]),i,j));
 return Q.every(([a,b])=>b-a===2&&a!==g||forest(P[a].filter(q=>P[b].includes(q))));
});
function low(V,S){
 const F=[];
 for(let m=0;m<4;m++){
  const T=mask[m].flatMap(p=>V[p]),R=I.map(()=>new Map());
  for(const w of T)for(const j of I){
   const k=enc(w.map((v,i)=>i===j?0:v));R[j].set(k,(R[j].get(k)??0)+1);
  }
  for(const p of mask[m])for(const w of S[p]){
   const ds=I.filter(j=>R[j].get(enc(w.map((v,i)=>i===j?0:v)))>1);
   if(ds.length<3)F.push([m,p,w.join(""),ds.join("")]);
  }
 }
 return F;
}
const A=[];
for(const T0 of RAW)for(const sw of [0,1]){
 const T=T0.map(P=>P.map(w=>[w[0],0,w[1+sw],1-w[2-sw]]));
 const S=at(T,3,0),t=count(S);
 if(![4,5].includes(t)||labs(S,2).length!==2)throw Error("actual double");
 A.push({T,S,t});
}
const N=[...load("fixture-11"),...load("fixture-12")], Z=new Map(),H={},control=[];
for(const {V,xc,bad} of N)if(xc===3)for(const sw of [0,1]){
 const P=V.map(Q=>Q.map(w=>[+w[0],+w[1+sw],+w[2-sw],0]));
 for(const g of [0,1])if(!(bad>>g&1))Z.set(g+"/"+sig(P),{P,g});
}
const C=[A.length,Z.size,0,0,0,0,0,0];
const K={};
for(const {T,S,t} of A)for(const {P,g} of Z.values()){
 for(const a0 of labs(P,1)){
  const J0=at(P,1,a0),ls=labs(J0,2);
  if(count(J0)!==t||ls.length!==2)continue;
  const ay=[a0,...labs(P,1).filter(i=>i!==a0)],by=[...ls,...labs(P,2).filter(i=>!ls.includes(i))];
  for(const x of perm(I))for(const d of D)for(const b of [0,1]){
   ++C[2];
   const Y=d.map(p=>P[p].map(w=>[x[w[0]],ay.indexOf(w[1]),by.indexOf(w[2])<2?by.indexOf(w[2])^b:by.indexOf(w[2]),0]));
   const U0=at(Y,1,0);if(sig(S)!==sig(U0))continue;++C[3];
   const V=T.map((Q,i)=>Q.concat(Y[i].filter(w=>w[1]!==0)));
   if(!raw(V))continue;++C[4];
   const g0=[0,1].find(k=>mask[g].every(p=>[k,k+1].includes(d.indexOf(p)))||mask[g].every(p=>!([k,k+1].includes(d.indexOf(p)))));
   if(g0===undefined)throw Error("mapped GOOD");
   if(!proper(V,g0))continue;++C[5];
   const F=low(V,S);if(!F.length){++C[7];continue;}
   ++C[6];const a=F.map(([m,p,w,k])=>k).sort().join(",");
   K[a]=(K[a]??0)+1;if(control.length<2)control.push({T,Y,S,g0,F});
  }
 }
}

if(C.join()!=="4,80,49152,64,32,16,16,0"||JSON.stringify(K)!==JSON.stringify({"02,02":16})||control.length!==2)throw Error("independent actual k3 double receipt");
text({C,K,control});store("fixture-14",{C,K,control});
});

run("N12 cost-four double pane literal signature",()=>{
const I=[0,1,2,3],P=I.flatMap(i=>I.slice(i+1).map(j=>[i,j])),M=I.map(i=>[i,(i+1)%4]),U=A=>[...new Set(A)];
const W=[
 [["100","010","110"],["000"],["200","001","201"],["011","300","301","311"]],
 [["100","010","110"],["000"],["200","001","201"],["011","300","310","311"]]
];
const perm=A=>A.length?A.flatMap((x,i)=>perm(A.filter((_,j)=>i!==j)).map(y=>[x,...y])):[[]];
const dihed=I.flatMap(i=>[1,3].map(s=>I.map(j=>(i+s*j)%4))),PX=perm(I);
const at=(V,j,z)=>V.map(T=>T.filter(w=>Number(w[j])===z));
const count=V=>V.flat().length,sig=V=>V.map(T=>T.slice().sort().join(",")).join("/");
function bin(V){return V.flatMap((T,p)=>U(T.map(w=>w.slice(1))).map(t=>[p,t,T.filter(w=>w.slice(1)===t)]).filter(t=>t[2].length>=2));}
function strictW(V){
 const F=V.flat(),out=[];
 for(const e of U(F.map(w=>w.slice(1)))){
  const G=V.map(T=>T.filter(w=>w.slice(1)===e));
  if(G.every(a=>a.length===1)&&U(G.flat().map(w=>w[0])).length===4)out.push(e);
 }
 return out;
}
function shape(id,swap,p,x,a,b,c,dir){
 const V=W[id].map(T=>T.map(w=>{
  const z=swap?[Number(w[2]),Number(w[1])]:[Number(w[1]),Number(w[2])];
  return x[Number(w[0])]+(dir===1?""+a+b[z[0]]:""+b[z[0]]+a)+c[z[1]];
 }));
 return p.map(i=>V[i]);
}
function forest(A){
 let T=U(A);
 for(;;){
  if(!T.length)return true;
  const f=[{},{}];for(const e of T)for(const s of [0,1])f[s][e[s]]=(f[s][e[s]]??0)+1;
  const R=T.filter(e=>f[0][e[0]]>=2&&f[1][e[1]]>=2);
  if(R.length===T.length)return false;T=R;
 }
}
const pair=(R,a,b)=>U(R.map(w=>w[a]+w[b]));
function raw(V){return V.every(T=>P.every(([i,j])=>forest(pair(T,i,j))));}
function actual(V,g){
 const A=M.map(J=>J.flatMap(p=>V[p]));
 return P.every(([i,j])=>{
  const T=A.map(R=>pair(R,i,j));
  return P.every(([a,b])=>(b-a===2&&a!==g)||forest(T[a].filter(v=>T[b].includes(v))));
 });
}
function mind(V,scope,axes,k){
 return M.every(J=>{
  const A=J.flatMap(p=>V[p]),B=J.flatMap(p=>scope[p]);
  return B.every(w=>axes.filter(j=>A.some(v=>v[j]!==w[j]&&I.every(i=>i===j||v[i]===w[i]))).length>=k);
 });
}
function maps(n){
 const out=[];
 for(let a=0;a<=n;a++)for(let b=0;b<=n+Number(a===n);b++)if(a!==b)out.push([a,b]);
 return out;
}
function merge(V,U1){return V.map((T,p)=>U(T.concat(U1[p])));}

const N=[...load("fixture-11"),...load("fixture-12")],A=new Map(),H={};
for(const {xc,V,bad} of N)if(xc===4)for(const s of [0,1]){
 const R=V.map(T=>T.map(w=>(s?w[0]+w[2]+w[1]:w)+"0"));
 for(const g of [0,1])if(!(bad>>g&1))A.set(g+"/"+sig(R),R);
}
for(const V of A.values())for(const r of U(V.flat().map(w=>Number(w[1])))){
 const S=at(V,1,r),n=count(S),b=U(S.flat().map(w=>w[2])).length,L=bin(S);
 if(![4,5].includes(n))continue;
 const t=U(L.map(([, ,R])=>R.map(w=>w[0]).sort().join(""))).length,k=[n,b,L.length,t].join("/");
 H[k]=(H[k]??0)+1;
}
const pos=[];
for(const id of [0,1])for(const s of [0,1]){
 const W0=shape(id,s,I,I,0,[0,1],[1,0],1),S=at(W0,3,0);
 pos.push([count(S),U(S.flat().map(w=>w[2])).length,bin(S).length,U(bin(S).map(([, ,R])=>R.map(w=>w[0]).sort().join(""))).length].join("/"));
}
const want={"4/4/0/0":8,"4/2/2/1":18,"4/2/0/0":8,"4/1/0/0":324,"4/1/2/2":108};
if(A.size!==700||pos.join()!=="5/2/2/2,4/2/2/2,4/2/2/2,5/2/2/2"||JSON.stringify(H)!==JSON.stringify(want))throw Error("literal double signature");
text({candidateMarks:A.size,H,pos});
});

run("Positive C receipt in N15 at incidence at most one",()=>{
const X=[0,1,2], U=A=>[...new Set(A)],pa=[[0,1],[0,2],[1,2]];
const pack=(x,y,z)=>64*x+8*y+z, un=(w,i)=>i===0?w>>6:i===1?(w>>3)&7:w&7;
const key=(w,i)=>i===0?w&63:i===1?(w>>6)*8+(w&7):(w>>3);
const point=(w,i,v)=>i===0?(w&63)+64*v:i===1?(w&199)+8*v:(w&248)+v;
const project=(T,i)=>U(T.map(w=>un(w,i))).sort((a,b)=>a-b);
const p2=(T,i,j)=>U(T.map(w=>8*un(w,i)+un(w,j)));
function cycle(T){
 const Q=Array.from({length:16},(_,i)=>i), root=(k)=>{while(k!==Q[k])k=Q[k];return k;};
 for(const k of T){const a=root(k>>3),b=root(8+(k&7));if(a===b)return true;Q[a]=b;}return false;
}
const rank=T=>pa.every(([i,j])=>!cycle(p2(T,i,j)));
const deficit=T=>X.reduce((s,i)=>s+project(T,i).length,0)-T.length-2;
function min2(T){
 const D=Array.from({length:3},()=>new Uint8Array(64));
 for(const w of T)for(const i of X)D[i][key(w,i)]++;
 return T.every(w=>X.reduce((s,i)=>s+(D[i][key(w,i)]>=2),0)>=2);
}
function good(V){
 const W=V.map((T,i)=>T.concat(V[(i+1)%4]));
 if(!min2(W[0])||!min2(W[2]))return false;
 for(const [i,j] of pa){
  const Q=W.map(T=>p2(T,i,j));
  for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)
    if(!(a===1&&b===3)&&cycle(Q[a].filter(v=>Q[b].includes(v))))return false;
 }
 return true;
}

const total=15, maxcost=1, cap=[4,7,7],cost=T=>T.reduce((s,R)=>s+project(R,0).length-1,0);
const permutations=P=>P.length?P.flatMap((v,i)=>permutations(P.filter((_,j)=>i!==j)).map(R=>[v,...R])):[[]];
function models(n){
 const U0=X.flatMap(x=>X.flatMap(y=>X.map(z=>pack(x,y,z)))),W=[],out=new Set();
 function go(i){
  if(W.length===n){
   if(!min2(W))return;const A=X.map(i=>project(W,i)),T=A.map(P=>permutations(P.map((_,j)=>j)));let best;
   for(const x of T[0])for(const y of T[1])for(const z of T[2]){
    const k=W.map(w=>pack(x[A[0].indexOf(un(w,0))],y[A[1].indexOf(un(w,1))],z[A[2].indexOf(un(w,2))])).sort((a,b)=>a-b).join(",");
    if(best===undefined||k<best)best=k;
   }
   out.add(best);return;
  }
  for(let j=i;j<=U0.length+W.length-n;j++){W.push(U0[j]);go(j+1);W.pop();}
 }
 go(0);return [...out].map(s=>s.split(",").map(Number));
}
function em(a,b,cap,skip){
 const out=[];
 function go(V,z){
  if(V.length===b){out.push(V);return;}
  for(let i=+skip;i<a;i++)if(!V.includes(i))go(V.concat(i),z);
  if(z<cap)go(V.concat(z),z+1);
 }
 go([],a);return out;
}
const C={};
for(const n of [7,6,4] )C[n]=models(n).map(W=>({W,A:X.map(i=>project(W,i).length)}));
const M=new Map();
function emb(A,n){
 const id=A.join("/")+"/"+n;if(M.has(id))return M.get(id);
 const T=[];
 for(const {W,A:B} of C[n])for(const x of em(A[0],B[0],4,false))for(const y of em(A[1],B[1],7,true))for(const z of em(A[2],B[2],7,false)){
  T.push({V:W.map(w=>pack(x[un(w,0)],y[un(w,1)],z[un(w,2)])),n});
 }
 M.set(id,T);return T;
}
function missing(T){
 const D=Array.from({length:3},()=>new Uint8Array(64));
 for(const w of T)for(const i of X)D[i][key(w,i)]++;
 let C;
 for(const w of T){
  const D0=X.filter(i=>D[i][key(w,i)]<2);
  if(D0.length<=1)continue;
  const S={w,D0};if(!C||D0.length<C.D0.length)C=S;
 }
 return C;
}
const P=[pack(0,0,0),pack(0,0,1)],Q=[pack(1,0,0),pack(1,0,1)];
const counts={patterns:0,seed:0,state8:0,state9:0,state10:0,state11:0,large8:0,large9:0,large10:0,large11:0,embed:0,disjoint:0,split:0,rank:0,cost:0,good:0,tight:0},R=[],seen=new Set();
function target(V,n){
 const id=n+"/"+V.map(R=>R.slice().sort((a,b)=>a-b).join(",")).join("/");
 if(seen.has(id))return;seen.add(id);++counts["state"+n];
 if(V.some(P=>!rank(P))||cost(V)>maxcost)return;
 const W=V.flat(),A=X.map(i=>project(W,i).length),F=missing(W);
 if(W.length===n){
  if(F)return;++counts["large"+n];
  for(const {V:H} of emb(A,total-n)){
   ++counts.embed;if(H.some(w=>W.includes(w)))continue;++counts.disjoint;
   for(let s=1;s<(1<<H.length)-1;s++){
    const L=H.filter((_,i)=>s>>i&1),R0=H.filter((_,i)=>!(s>>i&1));
    ++counts.split;if(!rank(L)||!rank(R0))continue;++counts.rank;
    const O=[V[0],L,R0,V[1]];
    if(cost(O)>maxcost)continue;++counts.cost;
    if(!good(O))continue;++counts.good;
    R.push(O.map(T=>T.map(w=>X.map(i=>un(w,i)).join(""))));
    if(O.reduce((s,R)=>s+deficit(R),0)!==0)continue;++counts.tight;
   }
  }
  return;
 }
 const S=F?U(F.D0.flatMap(j=>Array.from({length:Math.min(cap[j],A[j]+1)},(_,v)=>point(F.w,j,v)))):Array.from({length:Math.min(cap[0],A[0]+1)},(_,x)=>Array.from({length:Math.min(cap[1],A[1]+1)},(_,y)=>Array.from({length:Math.min(cap[2],A[2]+1)},(_,z)=>pack(x,y,z)))).flat(2);
 for(const w of S)if(un(w,1)!==0&&!W.includes(w))for(let j=0;j<2;j++)target(V.map((P,i)=>i===j?P.concat(w):P),n);
}
function go(s,max){
 if(s.length<4){for(let i=1;i<=Math.min(max+1,3);i++)go(s.concat(i),Math.max(i,max));return;}
 ++counts.patterns;const A=s.map((z,i)=>pack(i>>1,z,i&1));
 for(let b=0;b<16;b++){
  const V=[P.concat(A.filter((_,i)=>b>>i&1)),Q.concat(A.filter((_,i)=>!(b>>i&1)))];
  if(V.some(P=>!rank(P))||cost(V)>maxcost)continue;++counts.seed;for(const n of [8,9,11])target(V,n);
 }
}
go([],0);text({total,maxcost,models:Object.fromEntries(Object.entries(C).map(([k,V])=>[k,V.length])),counts,R:R.slice(0,8)});store("fixture-15",R);
});

run("N15 residual controls and cost-two GOOD labels",()=>{
const U=T=>[...new Set(T)],M=[[0,1],[1,2],[2,3],[3,0]];
const out={absent:[0,0],live:[0,0]};
for(const {V,L,bad,xc} of load("fixture-2").concat(load("fixture-3")))if(xc===2)
 for(const g of [0,1])if(!(bad>>g&1)){
  const id=L.map(x=>x[0]).sort().join(""),ori=[g,g+2].some(i=>M[i].slice().sort().join("")===id);
  const W=M.map(([i,j])=>U(V[i].concat(V[j]).map(w=>w.slice(1)))),K=W[g].filter(v=>W[g+2].includes(v));
  if(K.length===0&&ori)throw Error("oriented q2 absent");
  if(K.length&&!ori&&K.some(k=>V.flat().filter(w=>w.slice(1)===k).length!==4))throw Error("split q2 copies");
  out[K.length?"live":"absent"][+ori]++;
 }
const E=load("fixture-15");
if(E.length!==8)throw Error("N15 records"); const C=E.map(V=>{
 const X=V.map(P=>U(P.map(w=>w[0])));
 const K=[1,2].map(j=>U(V[0].map(w=>w[j])).filter(x=>V.every(P=>P.some(w=>w[j]===x))));
 if(X.some(T=>T.length!==1)||U(X.flat()).length!==4||!K.some(r=>r.length>=2))throw Error("direct actual lift");
 return K.map(r=>r.length);
});
text({out,N15literal:C});
});
}
run("Long and short chart inventory; true binary pair capacity",()=>{

const ensure=(b,m)=>{if(!b)throw Error(m);};
function partitions(s,k,a=1){
 if(!s)return [[]]; if(!k)return [];
 return Array.from({length:Math.max(0,s-a+1)},(_,i)=>a+i).flatMap(j=>partitions(s-j,k-1,j).map(T=>[j,...T]));
}
function profiles(W,w){
 const out=[];
 for(let n=0;n<=Math.floor((12-3*W)/2);n++){
  const m=n+w; if(m<1)continue;
  for(const pos of partitions(m-1,9-m)){
   if(pos.length>9-m)continue;
   const N=pos.map(p=>12+p).concat(Array(9-m-pos.length).fill(12)),b=Array(N.length).fill(0),d=b.slice();
   function go(s){
    if(s){
     for(let u=0;u<N.length;u++)if(N[u]>=14)
      for(let v=0;v<N.length;v++)if(u!==v){++b[u];++d[v];go(s-1);--b[u];--d[v];}
     return;
    }
    const p=N.map((u,i)=>Math.max(u===13?2:0,b[i]+2*d[i],b[i]&&u===14?2:0,d[i]&&u===12?5:0));
    if(3*w+2*n+p.reduce((a,b)=>a+b,0)>12)return;
    out.push({n,non12:N.filter(v=>v>12),panes:N.flatMap((u,i)=>b[i]||d[i]?[[u,b[i],d[i],p[i]]]:[]),rem:12-3*w-2*n-p.reduce((a,b)=>a+b,0)});
   }
   go(W-w);
  }
 }
 return out;
}
const multi=[];
for(let W=2;W<=4;W++) for(let a=0;a<=W;a++)for(let b=0;b<=W-a;b++){
 const qa=profiles(W,a),qb=profiles(W,b);
 ensure(!qa.length||!qb.length,`multi-w ${W}/${a}/${b}`);multi.push([W,a,b,qa.length,qb.length]);
}
const B=profiles(1,0);
ensure(B.length===1&&JSON.stringify(B[0])===JSON.stringify({n:4,non12:[13,14],panes:[[13,0,1,2],[14,1,0,2]],rem:0}),"a receiving width-nine max must have four narrows and exact two separate recipients");
const A=[];
for(let n=0;n<=2;n++){
 const m=n+1;
 for(const S of partitions(n,9-m)){
  const N=S.map(p=>12+p).concat(Array(9-m-S.length).fill(12));
  function go(z,spent,c,e,t){
   if(z===N.length){A.push({n,D:m+e+t,c,e,t,sh:S});return;}
   const u=N[z],M=u===12?[[0,0,0,0],[2,1,1,0],[3,0,1,0]]:u===13?[[2,0,1,0]]:[[0,0,1,0],[4,0,1,1]];
   for(const [price,dc,de,dt] of M)if(spent+price<=12&&n+c+dc<=2)go(z+1,spent+price,c+dc,e+de,t+dt);
  }
  go(0,3+2*n,0,0,0);
 }
}
const D=[0,1,2].map(n=>Math.max(...A.filter(z=>z.n===n).map(z=>z.D)));
ensure(JSON.stringify(D)==="[4,5,5]"&&A.filter(z=>z.D===5).every(z=>z.n+z.c===2),"opposite max D/mark equality");
const end=[];
for(const a of A)for(let nT=0;nT<=2;nT++)for(let S=0;S<=3;S++) {
 if(2*(18-a.D-6)>7+nT-1+2*S)continue;
 ensure(a.D===5&&nT===2&&S===3&&a.n+a.c===2,"short quota strict equality");
 end.push([a.n,a.c,a.t]);
}
const shells=[];
for(let t=0;t<=8;t++)for(let n=15;n<=29;n++)for(let k=1;k<=12;k++)for(let d=0;d<=1;d++){
 if(k<1+2*d||n-12-2*t<0||n-12-2*t!==2-k+d)continue;
 if(t===1&&n===15&&k===1)continue;
 if(k===2&&t>0&&n<2*t+13)continue;
 ensure(t>=2&&k===1+2*d,"every b host uses at least two C middles and has one b capacity");shells.push([n,k,d,t]);
}
ensure(4*2>4+(8-2-4),"short liability impossible");
function sizes(st,k=4){ if(!st)return [[]];return Array.from({length:Math.min(st,k)},(_,i)=>i+1).flatMap(a=>sizes(st-a,a).map(xs=>[a,...xs]));}
const E=[0,0,1,2,4],Es=Array.from({length:10},(_,i)=>sizes(i)).flat().filter(S=>S.reduce((s,x)=>s+E[x],0)>=8);
ensure(JSON.stringify(Es)==="[[4,4],[4,4,1]]","eight true pairs need two quartets");
text({multiCases:multi.length,B,D,equality:[...new Set(end.map(JSON.stringify))].sort(),bShells:shells.length,eightPairShapes:Es});
});
