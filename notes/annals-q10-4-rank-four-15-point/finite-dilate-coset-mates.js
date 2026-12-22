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

const F=[[0,0,0,0],[3,12,0,6],[4,0,1,0],[1,0,1,6],[2,0,2,0],[5,0,2,6],[0,0,3,1],[4,1,3,7],[0,2,3,13],[4,0,4,1],[2,1,4,7],[4,2,4,13],[2,0,5,1],[0,1,5,7],[2,2,5,13]];
const eN=[0,0,1,0],eT=[0,0,0,1],eX=[1,0,0,0],eY=[0,1,0,0],toric=[eN,eT];
const rejected=[[0,-1,0,2],[0,-5,0,12],[0,1,0,11],[0,7,0,10]];
const raw=branchAudit(F),detA=determinantAudit(F);
assert(!raw.pure.length&&sorted(raw.tails.map(x=>x.normal))===sorted(toric.concat(rejected))&&sorted(detA.leaks)===sorted(toric.concat(rejected)),"actual raw branches, two independent audits");
const ec6=[0,2,4],hc=[6,9,12],ic=[8,11,14];
function has(C,V){return C.some(a=>pkey(a)===pkey(V));}
for(const v of rejected){
 const C=Object.values(partition(F,v));
 assert(has(C,[3,5])&&(has(C,hc)||has(C,ic)),"each weighted-excluded line contains the actual contradiction pair and A-type triangle");
}
function detN(A){return A.length===1?A[0][0]:A[0].reduce((s,x,j)=>s+(j%2?-1:1)*x*detN(A.slice(1).map(l=>l.filter((_,k)=>j!==k))),0);}
assert(detN([F[11],F[10],F[6],F[3]])===-1&&affine(F)[1]===18,"true primitive nonproduct stencil");
function cyc(d){
 function div(A,B){
  const out=Array(A.length-B.length+1).fill(0),a=A.slice(),k=B.length-1;
  for(let j=a.length-1;j>=k;j--){const v=a[j];out[j-k]=v;for(let l=0;l<=k;l++)a[j-k+l]-=v*B[l];}
  assert(a.every(x=>!x),"exact cyclotomic polynomial");return out;
 }
 const M=new Map();for(let n=1;n<=d;n++)if(d%n===0){
  let a=Array(n+1).fill(0);a[0]=-1;a[n]=1;
  for(const [k,f] of M)if(n%k===0)a=div(a,f);
  M.set(n,a);
 }
 const P=M.get(d),k=P.length-1,U=[];
 for(let j=0;j<d;j++){
  const v=Array(d).fill(0);v[j]=1;
  for(let i=d-1;i>=k;i--){const x=v[i];if(x)for(let a=0;a<=k;a++)v[i-k+a]-=x*P[a];}
  U.push(v.slice(0,k));
 }
 return q=>{const m=Array(k).fill(0);for(const x of q){const v=U[mod(x,d)];for(let i=0;i<k;i++)m[i]+=v[i];}return m.every(x=>!x);};
}
const c12=cyc(12),C=toric.map(l=>Object.values(partition(F,l)));
let nPhases=[],tPhases=[];
for(let x=0;x<12;x++)for(let y=0;y<12;y++)for(let z=0;z<12;z++){
 const n0=C[0].every(B=>c12(B.map(j=>dot(F[j],[x,y,0,z]))));
 const t0=C[1].every(B=>c12(B.map(j=>dot(F[j],[x,y,z,0]))));
 const wantN=(x===0||x===6)&&!mod(6*z-3*x-6,12)&&[4,8].includes(mod(y+6*z,12));
 const wantT=!mod(6*x,12)&&[4,8].includes(mod(4*x+z,12));
 assert(n0===wantN&&t0===wantT,"exact cube-sign phases on both retained lines");
 if(n0)nPhases.push([x,y,z]);if(t0)tPhases.push([x,y,z]);
}
assert(nPhases.length===24&&tPhases.length===144,"both exact unit coset counts in C12");
assert(tPhases.some(a=>pkey(a)==="0,0,4"),"actual t-line phase trivial on all common physical invariant shifts");
const finiteToy=[[0,0,0],[0,1,0],[0,0,1],[1,0,0],[1,1,0],[1,0,1]];
const scale=720,d=84,cz=cyc(d),all=[];
for(let i=0;i<84;i++){
 all.push([42,i,mod(13*i,84)],[i,28,56],[i,56,28]);
 for(let j=0;j<50;j++)all.push([mod(i+11*j,84),mod(3*i+7*j+1,84),mod(17*i+13*j+2,84)]);
}
let partitionChecks=0,positive=0,groupsWithGenuineTies=0;
for(const q of all){
 const w=finiteToy.map(a=>mod(dot(a,q),d)),D=new Map();
 for(const v of w){const k=mod(v*scale,d);(D.has(k)?D.get(k):(D.set(k,[]),D.get(k))).push(v);}
 const zeroByBlocks=[...D.values()].every(cz);
 const zeroByDil=w.every((_,j)=>cz(w.map(v=>mod(v*(1+j*scale),d))));
 const exactUnit=q[0]===42||[28,56].includes(q[1])&&q[2]===84-q[1];
 assert(zeroByBlocks===zeroByDil&&zeroByBlocks===exactUnit,"finite Vandermonde grouping equals exact common-dilate unit evaluation");
 if(zeroByBlocks){positive++;if(D.size>1)groupsWithGenuineTies++;}partitionChecks++;
}
function toyf(x,y,z){
 return (mod(x,2)?-1:1)*(mod(y*y+3*y*z+z,5)-2)+[2,-1,3,0,1,-2][mod(x,6)]*[2,-1,-1][mod(y+2*z,3)];
}
const P1=(g,x,y,z)=>[0,1,2,3,4,5].reduce((s,k)=>s+(k%2?-1:1)*g(mod(x-k,6),y,z),0);
function P2(g,x,y,z){
 let b=0,c=0;
 for(let i=0;i<6;i++)for(let j=0;j<6;j++){
  const a=g(x,mod(y-i,6),mod(z-j,6));b+=a;if(!mod(i+2*j,3))c+=a;
 }
 return 3*c-b;
}
let proj=0;
for(let x=0;x<6;x++)for(let y=0;y<6;y++)for(let z=0;z<6;z++){
 const p=[x,y,z],base=(x,y,z)=>toyf(mod(x,6),mod(y,6),mod(z,6));
 assert(finiteToy.reduce((n,w)=>n+base(...sub(p,w)),0)===0,"finite exact overlapping spectral toy of dimension two");
 const r1=(...p)=>6*base(...p)-P1(base,...p),r2=(...p)=>36*base(...p)-P2(base,...p);
 assert(P2(r1,...p)===36*r1(...p)&&P1(r2,...p)===6*r2(...p),"finite bounded twisted-averaging extraction in both orders");
 proj++;
}

const packets=[F.slice(0,6),F.slice(6)];
const parity={r4232:0,r4234:0};
for(let x=0;x<12;x++)for(let y=0;y<12;y++){
 if(nPhases.concat(tPhases).every(([a,b])=>mod(a*x+b*y,12)===6))parity.r4234++;
 const yes=[1,2].every(k=>mod(3*x+2*k*y,6)===3);
 assert(yes===(mod(x,2)===1&&!mod(y,3)),"physical intersection parity of prior common-mate stencil");
 if(yes)parity.r4232++;
}
assert(parity.r4232===24&&!parity.r4234,"finite simultaneous sign condition: actual positive vs impossible");
const L=18,s=k=>k<0?-1:1,one=k=>1;
const words=[s,one,k=>mod(k,2)?-1:1,k=>-s(k)];
const G=([x,y])=>(mod(x,2)?-1:1)*[1,-1,0][mod(y,3)];
const K=([x,y])=>(mod(y,2)?-1:1)*[1,1,-1,-1,0,0][mod(x,6)];
const nSrc=(p,g=s)=>Number(!mod(p[2],L)&&!mod(p[3],6)&&g(p[2]/L)*G(p)>0);
const tSrc=(p,g=s)=>Number(!mod(p[3]-3,L)&&g((p[3]-3)/L)*K(p)>0);
const A=(p,g=s,h=s)=>nSrc(p,g)+tSrc(p,h);
const nB=([x,y,n,t])=>Number(mod(n,L)<3?!mod(t,6)&&mod(y,3)!==2:mod(n,L)<6&&mod(t,6)===1);
const tB=([x,y,n,t])=>Number([3,4,9,10,16].includes(mod(t,L)));
const B=p=>nB(p)+tB(p), direct=(T,S,p)=>T.reduce((z,a)=>z+S(sub(p,a)),0);
const nPair=p=>nSrc(p)+nSrc(sub(p,eX)),tPair=p=>tSrc(p)+tSrc(sub(p,eY));
let native=0,pairChecks=0,axes=0;
for(let x=-1;x<=4;x++)for(let y=-2;y<=3;y++)for(let n=-21;n<=21;n++)for(let t=-22;t<=23;t++){
 const p=[x,y,n,t],b=B(p);
 const bk=packets.map(P=>direct(P,q=>A(q,one,one),p));
 assert(b<=1&&bk[0]+bk[1]===b,"literal periodic reference and explicit fixed B");
 for(const g of words)for(const h of words){assert(A(p,g,h)<=1&&packets.every((P,j)=>direct(P,q=>A(q,g,h),p)===bk[j]),"actual incompatible-profile choices preserve each fixed positive packet target");native++;}
 if(x===0||x===1){
  for(const v of [[2,0,0,0],[0,3,0,0],[0,0,18,0],[0,0,0,6]]){assert(nPair(add(p,v))===nPair(p),"individual e_x mate for n branch");pairChecks++;}
  for(const v of [[6,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,18]]){assert(tPair(add(p,v))===tPair(p),"individual e_y mate for t branch");pairChecks++;}
 }
}
const fN=p=>A(p)-A(sub(p,[0,0,L,0])),fT=p=>A(p)-A(sub(p,[0,0,0,L]));
for(let x=-6;x<=6;x++)for(let y=-6;y<=6;y++)for(let n=-1;n<=1;n++)for(let t=-1;t<=1;t++){
 const a=[x,y,n,t],cN=n===0&&!mod(t,6)&&mod(x,2)===1&&!mod(y,3);
 const cT=t===0&&!mod(x,6)&&mod(y,2)===1;
 let okN=true,okT=true;
 for(let u=0;u<6;u++)for(let v=0;v<6;v++){
  const pn=[u,v,0,0],pt=[u,v,0,3];
  assert(fN(pn)===G(pn)&&fT(pt)===K(pt),"literal first differences are the two true single-height profiles");
  if(fN(pn)+fN(sub(pn,a)))okN=false;
  if(fT(pt)+fT(sub(pt,a)))okT=false;
 }
 assert(okN===cN&&okT===cT&&!(okN&&okT),"exact incompatible original single-layer antiperiods");
 axes++;
}
return {F,raw,detA,nPhaseCount:nPhases.length,tPhaseCount:tPhases.length,partitionChecks,positive,groupsWithGenuineTies,finiteExtraction:proj,parity,native,packetRows:2*native,pairChecks,axes};
})();
process.stdout.write(JSON.stringify(result, null, 2));
