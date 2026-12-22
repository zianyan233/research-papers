"use strict";
// Self-contained exact finite replay; run with Node.js.
const result = (function(){
"use strict";
const assert=(u,m)=>{if(!u)throw Error(m);};
const mod=(a,b)=>((a%b)+b)%b;
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const bg=(a,b)=>b?bg(b,a%b):a<0n?-a:a;
const add=(a,b)=>a.map((x,j)=>x+b[j]),sub=(a,b)=>a.map((x,j)=>x-b[j]),dot=(a,b)=>a.reduce((s,x,j)=>s+x*b[j],0);
const Z=[0,0,1,0],W=[0,0,0,1],zero=[0,0,0,0];
const P=[[0,0],[1,0],[2,1],[3,2]];
const tile=(M,h,c)=>[[[0,0],[1,0],[2,0]],[[0,0],[1,0],[2,2*M]],[[0,0],[0,M],[1,1],[1,1+M]],[[0,0],[0,M],[h,c],[h+1,c],[h+2,c]]].flatMap((A,j)=>A.map(q=>P[j].concat(q)));
const r4209=(m,n)=>[[[0,0],[2,0],[4,0]],[[0,0],[2,0],[4,2*n]],[[0,0],[3,0],[0,1],[3,1]],[[0,0],[3,0],[0,1],[2,2*m],[4,4*m]]].flatMap((A,j)=>A.map(q=>P[j].concat(q)));
const transform=(h)=>{const d=gcd(h,2);return [0,-h/d,2/d,0];};
const pkey=A=>A.join(",");
const sorted=A=>A.map(pkey).sort().join("|");
const bp=a=>{const d=a.reduce(bg,0n);if(!d)return a;return a.map(x=>x/(a.find(x=>x)<0n?-d:d));};
const np=a=>{const d=a.reduce(gcd,0);if(!d)return a;return a.map(x=>x/(a.slice().reverse().find(x=>x)<0?-d:d));};
const is0=a=>a.every(x=>!x),ip=a=>a.findIndex(x=>x!==0n);
const be=(a,b)=>{const j=ip(b);return bp(a.map((x,k)=>x*b[j]-a[j]*b[k]));};
const br=(R,a)=>{for(const b of R)if(a[ip(b)])a=be(a,b);return a;};
function det(a){return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);}
function normal(R){return np([0,1,2,3].map(j=>(j%2?-1:1)*det(R.map(r=>r.filter((_,k)=>j!==k)))));}
function partition(F,l){
 const G={};F.forEach((a,j)=>{(G[dot(l,a)]??=[]).push(j);});return G;
}
function branchAudit(F){
 const A=F.map(q=>q.map(BigInt)),E=[Z,W].map(q=>q.map(BigInt)),diag=[0,0,0,0,0],seen=new Set(),tails=[],pure=[];
 function walk(R){
  const k=R.map(pkey).join("|");if(seen.has(k))return;seen.add(k);diag[R.length]++;
  if(R.length===4)return;
  const C=[];A.forEach((a,i)=>{const c=C.find(C=>is0(br(R,sub(a,A[C[0]]))));if(c)c.push(i);else C.push([i]);});
  const s=C.find(c=>c.length===1);
  if(!s){
   if(E.every(e=>is0(br(R,e))))pure.push({rank:R.length,classes:C});
   else{assert(R.length===3,"unresolved vertical leaf is one primitive line");tails.push({normal:normal(R.map(row=>row.map(Number))),classes:C});}
   return;
  }
  for(const t of C)if(t!==s){
   const a=bp(br(R,sub(A[s[0]],A[t[0]])));
   assert(!is0(a),"independent new pairing row");
   walk(R.map(b=>b[ip(a)]?be(b,a):b).concat([a]).sort((a,b)=>ip(a)-ip(b)));
  }
 }
 walk([]);
 return {diag,pure: pure.map(a=>a.rank).sort(),tails};
}
function determinantAudit(F){
 const D=new Map(),N=new Map(),res=new Map();for(let i=0;i<F.length;i++)for(let j=0;j<i;j++){let d=np(sub(F[i],F[j]));D.set(pkey(d),d);}
 const R=[...D.values()];let tri=0;
 for(let i=0;i<R.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const l=normal([R[i],R[j],R[k]]);tri++;
  if(!l[2]&&!l[3])continue;
  const key=pkey(l);if(N.has(key))continue;
  N.set(key,l);
  if(Object.values(partition(F,l)).every(s=>s.length>1))res.set(key,l);
 }
 return {distinctPairDirections:R.length,triangles:tri,checkedVerticalNormals:N.size,leaks:[...res.values()].sort((a,b)=>pkey(a).localeCompare(pkey(b)))};
}
function affine(F){
 const C={};for(let i=0;i<F.length;i++)for(let j=0;j<i;j++){const k=pkey(add(F[i],F[j]));C[k]=(C[k]??0)+1;}
 const a=Object.values(C).filter(x=>x>1).sort();
 return [a.length,a.reduce((s,x)=>s+x*(x-1)/2,0),a];
}

const R=7,L=168,vn=[0,0,1,0],vt=[0,0,0,1],ve=[0,0,-1,1],levels=[vn,vt,ve];
const H=[[0,0],[0,1],[1,2],[2,2],[2,1],[1,0]];
const F=H.map(([n,t],j)=>[j%2,0,R*n,R*t])
 .concat(H.map(([n,t],j)=>[[2,5,4,7,6,9][j],0,29+2*R*n,56+2*R*t]))
 .concat([0,1,2].map(y=>[0,y,84,141]));
function detN(A){return A.length===1?A[0][0]:A[0].reduce((s,x,j)=>s+(j%2?-1:1)*x*detN(A.slice(1).map(r=>r.filter((_,k)=>j!==k))),0);}
const rankProof=[[13,3,2,1],[13,6,2,1],[13,12,6,1]].map(J=>detN(J.map(j=>F[j])));
assert(rankProof.join()==="-147,-112,561"&&rankProof.reduce(gcd,0)===1,"actual primitive rank four from exact minor gcd");
assert(affine(F)[0]===1&&affine(F)[1]===3,"bare affine invariant excludes direct product and distinguishes prior stencils");
const Aq=branchAudit(F),Dq=determinantAudit(F),C=levels.map(v=>partition(F,v));
assert(!Aq.pure.length&&sorted(Aq.tails.map(o=>o.normal))===sorted(levels)&&sorted(Dq.leaks)===sorted(levels),"all actual nonzero terminal lines exactly the three dependent heights");
assert(pkey(add(vn,ve))===pkey(vt),"ambient height dependence");
for(const [i,set] of C.entries()){
 const classes=Object.values(set);assert(classes.length===7&&classes.filter(a=>a.length===2).length===6&&hasTriple(classes),"exact packet group sizes");
 for(const group of classes)for(const a of group)for(const b of group){
  assert(!mod(F[a][2]-F[b][2],R)&&!mod(F[a][3]-F[b][3],R),"literal stable packet residue in every projected bin");
 }
 if(i===0)assert(hasPair(classes,[0,1])&&hasPair(classes,[2,5])&&hasPair(classes,[6,7]),"n coefficient clauses");
 if(i===1)assert(hasPair(classes,[0,5])&&hasPair(classes,[1,4])&&hasPair(classes,[6,11]),"t coefficient clauses");
 if(i===2)assert(hasPair(classes,[0,3])&&hasPair(classes,[1,2])&&hasPair(classes,[7,8]),"diagonal coefficient clauses");
}
function hasPair(A,v){return A.some(a=>pkey(a)===pkey(v));}
function hasTriple(A){return hasPair(A,[12,13,14]);}
function div(A,B){
 const out=Array(A.length-B.length+1).fill(0),a=A.slice(),k=B.length-1;
 for(let i=a.length-1;i>=k;i--){
  const x=a[i];out[i-k]=x;
  for(let j=0;j<=k;j++)a[i-k+j]-=x*B[j];
 }
 assert(a.every(x=>!x),"exact cyclotomic division");return out;
}
const phis=new Map();
for(let n=1;n<=42;n++)if(42%n===0){
 let a=Array(n+1).fill(0);a[0]=-1;a[n]=1;
 for(const [d,f] of phis)if(n%d===0)a=div(a,f);
 phis.set(n,a);
}
const c42=phis.get(42),degree=c42.length-1;
const powers=Array.from({length:42},(_,n)=>{
 const a=Array(42).fill(0);a[n]=1;
 for(let j=a.length-1;j>=degree;j--){const q=a[j];if(q)for(let a0=0;a0<=degree;a0++)a[j-degree+a0]-=q*c42[a0];}
 return a.slice(0,degree);
});
const complete=[0,0,0];let combinations=0;
for(let x=0;x<42;x++)for(let y=0;y<42;y++)for(let v=0;v<42;v++){
 for(let j=0;j<3;j++){
  const phase=j===0?[x,y,0,v]:[x,y,v,0];
  const ok=Object.values(C[j]).every(B=>is0(B.reduce((s,k)=>add(s,powers[mod(dot(phase,F[k]),42)]),Array(degree).fill(0))));
  const want=x===21&&(y===14||y===28)&&mod(7*v,42)===0;
  assert(ok===want,"exact cyclotomic unit-bin verification on actual offsets");
  if(ok)complete[j]++;combinations++;
 }
}
const G=([x,y])=>(mod(x,2)?-1:1)*[1,-1,0][mod(y,3)];
const flags=[[0,0],[0,3],[3,0]],origin=[0,3,4],ctr=([x,y,n,t])=>[mod(n,R),mod(t,R)];
const phase=(i,p)=>dot(levels[i],p);
const mark=(i,p)=>pkey(ctr(p))===pkey(flags[i]);
const step=k=>k<0?-1:1,one=k=>1,words=[step,one,k=>mod(k,2)?1:-1,k=>-step(k)];
function a(i,p,s){
 const q=phase(i,p);
 return Number(mark(i,p)&&!mod(q-origin[i],L)&&s((q-origin[i])/L)*G(p)>0);
}
function A(p,S=[step,step,step]){return S.reduce((u,s,i)=>u+a(i,p,s),0);}
const ref=p=>A(p,[one,one,one]);
function b(i,p){
 let g=0;
 for(const B of Object.values(C[i])){
  const q=sub(p,F[B[0]]),h=phase(i,q);if(!mark(i,q)||mod(h-origin[i],L))continue;
  g+=B.length===3?1:Number(mod(p[1],3)!==2);
 }
 return g;
}
const B=p=>b(0,p)+b(1,p)+b(2,p);
const direct=(P,p)=>F.reduce((s,v)=>s+P(sub(p,v)),0);
const vs=[[0,0,L,0],[0,0,0,L],[0,0,0,L]];
const range=Array.from({length:3},(_,i)=>{const Q=F.map(v=>phase(i,v));return [Math.min(...Q),Math.max(...Q)];});
assert(range.every(([a,b])=>b-a<L),"exact disjoint layer spacing for all three heights");
const shift=(v,z)=>v.map(x=>x*z);
function copy(P,i,v=vs[i],masked=false){
 return p=>{
  if(masked&&!mark(i,p))return P(p);
  const q=Math.floor((phase(i,p)-(masked?origin[i]:0))/phase(i,v));
  return P(sub(p,shift(v,q)));
 };
}
const point=[0,0,10,14],bad1=copy(copy(A,0),1),bad2=copy(copy(A,1),0);
const bad=[direct(A,point),direct(bad1,point),direct(bad2,point)];
assert(bad.join()==="1,2,2"&&F.map((v,i)=>[i,bad1(sub(point,v))]).filter(r=>r[1]).map(r=>r[0]).join()==="0,3","literal double hit from BOTH commuting true-axis copies");
let badWidths=0,phaseWindows=0;
for(let i=1;i<=20;i++)for(let j=1;j<=20;j++){
 const bad=copy(copy(A,0,shift(vs[0],i)),1,shift(vs[1],j));
 assert(direct(bad,point)===2,"every tested common-multiple width, not a small-cut effect");badWidths++;
}
let native=0,component=0,targetPeriodChecks=0,masked=0;
const samplesN=[-175,-168,-161,-150,-19,-14,-7,-4,0,3,7,10,14,21,29,43,57,84,146,161,168,175];
const samplesT=[-175,-168,-161,-150,-19,-14,-7,-3,0,3,7,10,14,21,29,42,56,63,84,141,161,168,175];
const orders=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const repaired=orders.map(J=>J.reduce((P,i)=>copy(P,i,vs[i],true),A));
const tuples=[];for(const a of words)for(const b of words)for(const c of words)tuples.push([a,b,c]);
for(let x=0;x<2;x++)for(let y=-1;y<=3;y++)for(const n of samplesN)for(const t of samplesT){
 const p=[x,y,n,t],z=B(p);
 assert(z<=1&&direct(ref,p)===z,"explicit actual B, never triple-counted on a target residue");
 for(const S of tuples){assert(A(p,S)<=1&&direct(q=>A(q,S),p)===z,"all tested independent phase words share identical literal Boolean B");native++;}
 for(let i=0;i<3;i++){assert(direct(q=>a(i,q,step)-a(i,q,one),p)===0,"independent actual signed ridge, not just a character");component++;}
 for(const P of repaired){assert(P(p)===ref(p)&&direct(P,p)===z,"masked real-chart repair selects actual bits and preserves exact B");masked++;}
 for(const v of [[1,0,0,0],[0,3,0,0],vs[0],vs[1]]){assert(B(add(p,v))===z,"actual B period");targetPeriodChecks++;}
}
function carry(i,j){
 const u=mod(7*i,23),v=mod(7*(j-i),23),w=mod(7*j,23),c=(u+v-w)/23;
 assert(c===0||c===1,"Boolean floor carry");return c;
}
function denseRef(p){return Number(!mod(p[2],R)&&!mod(p[3],R)&&G(p)>0);}
function dense(p){
 if(mod(p[2],R)||mod(p[3],R))return 0;
 return Number(G(p)*(carry(p[2]/R,p[3]/R)?-1:1)>0);
}
const denseOverfill=direct(dense,[0,0,0,0]);
assert(denseOverfill===3&&direct(denseRef,[0,0,0,0])===3,"dense signed carry is genuine kernel but not genuine packing");
let carryRows=0;
for(let x=0;x<2;x++)for(let y=0;y<3;y++)for(let i=-12;i<14;i++)for(let j=-13;j<15;j++)for(const [u,v] of [[0,0],[1,0],[0,1]]){
 const p=[x,y,R*i+u,R*j+v];
 assert(direct(dense,p)===direct(denseRef,p),"exact overlapping Boolean carry preserves integer convolution, but fails actual capacity");carryRows++;
}
return {F,physical:F.map(([x,y,n,t])=>[x,y,n,n+t]),rankProof,affine:affine(F),projection:[Aq,Dq],C,range,unitPhases:complete,unitPhaseTrials:combinations,c42,bad,badWidths,native,component,targetPeriodChecks,masked,denseOverfill,carryRows};
})();
process.stdout.write(JSON.stringify(result, null, 2));
