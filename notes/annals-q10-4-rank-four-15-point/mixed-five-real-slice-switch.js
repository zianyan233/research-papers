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
const labels=[[0,3,12],[1,4,13],[2,5,14],[6,7],[8,9],[10,11]],ref=[0,1,2,6,8,10];
const f0=[0,0,1,0],f1=[0,-1,2,0],f2=[0,-1,1,0],f5=[0,-5,2,0];
let raw=[];
for(const [M,h,c,E] of [[13,0,4,[f0,f1,f2]],[13,0,26,[f0,f1,f2]],[13,5,0,[f5]],[17,0,4,[f0,f1,f2]],[17,0,34,[f0,f1,f2]]]){
 const F=tile(M,h,c),a=branchAudit(F),b=determinantAudit(F);
 assert(sorted(a.tails.map(x=>x.normal))===sorted(E)&&sorted(b.leaks)===sorted(E),"two independent exact projection auditors");
 assert(F.length===15&&new Set(F.map(pkey)).size===15,"fifteen distinct physical offsets");
 assert(pkey(sub(F[8],F[6]))===pkey(add(Z,W)),"literal z+w generator");
 assert(pkey(sub(F[6],add(F[3],F[3])))===pkey([0,1,0,0]),"actual y generator from heads");
 const coef=Object.fromEntries(E.map(l=>[pkey(l),partition(F,l)]));
 if(h===0){
  assert(JSON.stringify(coef[pkey(f1)]["-1"])==="[6,7]","isolated pair on first rejected oblique line");
  assert(JSON.stringify(coef[pkey(f2)]["1"])==="[1,4]"&&JSON.stringify(coef[pkey(f2)]["2"])==="[2,5]"&&JSON.stringify(coef[pkey(f2)]["-2"])==="[10,11,12]","weighted coefficients on second oblique line");
  assert(JSON.stringify(coef[pkey(f0)])===JSON.stringify({0:[0,3,6,7,10,11,12],1:[1,4,8,9,13],2:[2,5,14]}),"physical z slices for the genuine free line");
 }else{
  assert(Object.values(coef[pkey(f5)]).map(a=>a.join()).sort().join("|")===labels.map(a=>a.join()).sort().join("|"),"oblique free line has separate literal pairs and triples");
 }
 raw.push({M,h,c,raw:a,independent:b,coef,pairSums:affine(F)});
}
assert(affine(tile(13,0,4))[0]===11&&affine(r4209(1,3))[0]===8&&affine(r4209(2,7))[0]===8,"bare real-affine comparison, not a choice of labelled plane");
function whole(F,A,p){return F.reduce((a,v)=>a+A(sub(p,v)),0);}
function figure(M,h,c,Q){
 const F=tile(M,h,c),d=gcd(h,2),l=transform(h),n=d*M;
 assert(new Set(F.map(pkey)).size===15,"literal distinctness on capacity tests");
 const e=[...new Set(F.map(v=>dot(l,v)))],sh=e.map(v=>labels.map((a,j)=>dot(l,F[ref[j]])===v?j:-1).filter(j=>j>=0));
 const min=Math.min(...e),max=Math.max(...e);
 function chart(p){
  const [x,y,z,w]=p,q=Math.floor(y/2),r=w-c*q;
  return [d===2?mod(y,2)*M+mod(r,M):mod(r,M),mod(x-q,3),mod(Math.floor(r/M),2)];
 }
 function signed(p,P,clean=false){
  const [u,z,s]=chart(p);
  if(!(Math.floor(P/2**u)%2))return 0;
  return [1,-1,0][mod(z+(clean?0:u%3),3)]*(s?-1:1)*(clean?1:u%2?-1:1);
 }
 function reps(v,L){
  const e=d===2?[0,1]:[mod(v,2)];
  const r=[];
  for(const y of e)for(let x=0;x<3;x++)for(let w=0;w<L;w++){
   const z=(h*y+d*v)/2;assert(Number.isInteger(z),"true primitive height reps");r.push([x,y,z,w]);
  }
  return r;
 }
 function positive(v,p,z,Q){return dot(l,p)===v&&signed(p,z,Q)>0?1:0;}
 let c1=0,c2=0,c3=0,hist={};
 if(Q){
  for(let roster=0;roster<2**n;roster++){
   let theory=true,direct=true;
   for(let j=0;j<e.length;j++)for(const p of reps(e[j],2*M)){
    const A=q=>positive(0,q,roster,false);
    const s=q=>dot(l,q)===0?signed(q,roster,false):0;
    assert(whole(F,s,p)===0,"each signed slice annihilates independently");c1++;
    const g=whole(F,A,p);c2++;
    if(g>1)direct=false;
    if(sh[j].filter(k=>Math.floor(roster/2**chart(sub(p,F[ref[k]]))[0])%2).length>1)theory=false;
   }
   assert(theory===direct,"sharp group-intersection capacity test against literal packing");
   if(theory){const pop=roster.toString(2).replace(/0/g,"").length;hist[pop]=(hist[pop]??0)+1;}
  }
 }
 const veto=[0,-1,-2].includes(h)&&mod(c,M)===0;
 for(let j=0;j<n;j++){
  let ok=true;
  for(const a of e)for(const p of reps(a,2*M)){
   const g=whole(F,q=>positive(0,q,2**j,true),p);
   assert(whole(F,q=>dot(l,q)===0?signed(q,2**j,true):0,p)===0,"single active chart exact signed slice zero");
   if(g>1)ok=false;c3++;
  }
  assert(ok!==veto,"literal one-chart pass iff real c mod M gate");
 }
 return {F,d,l,chart,signed,reps,counts:{M,h,c,n,heightGroups:e.map((v,j)=>[v,sh[j]]),veto,allRostersSignedRows:c1,allRostersCapacityRows:c2,singleChartRows:c3,hist},L:max-min+1+mod(max-min,2)};
}
const objects=[];
for(const [M,h,c,Q] of [[13,0,4,false],[13,0,26,false],[13,5,0,false],[17,0,4,false],[17,0,34,false],[5,0,2,true],[5,-1,2,true],[5,-2,2,true],[5,-2,10,true],[5,-4,0,true],[5,2,0,true],[5,7,2,true],[5,-1,10,true]])objects.push(figure(M,h,c,Q));
const witnesses=[];
for(const o of objects.filter(t=>!t.counts.veto)){
 const {M,h,c}=o.counts,{F,d,l,L,chart,signed}=o;
 assert(L%2===1,"odd layers, exact vertical period implication");
 const theta=k=>+(k<0);
 const Src=(p,mode)=>{const k=dot(l,p)/L;if(!Number.isInteger(k))return 0;return Number(signed(p,1,true)*(mode&&theta(k)?-1:1)>0);};
 const R=p=>Src(p,0),A=p=>Src(p,1),B=p=>whole(F,R,p);
 const periods=[[3,0,0,0],[0,12*L*M,0,0],[0,0,L,0],[0,0,0,2*M]];
 let n=0,periodChecks=0,badPeriodChecks=0;
 for(let y=-4;y<=5;y++)for(let x=-1;x<=3;x++)for(let z=-L-4;z<=L+4;z++)for(let w=-M;w<2*M;w++){
  const p=[x,y,z,w],want=B(p);
  assert(want<=1&&whole(F,A,p)===want,"every literal native same target around both sides of aperiodic layer switch");n++;
  if(x===0&&y>=-1&&y<=1&&mod(w,3)===0)for(const v of periods){
   assert(R(add(p,v))===R(p)&&B(add(p,v))===want,"reference source and actual target period");periodChecks++;
  }
 }
 function site(k){const y=d===2?0:mod(k*L,2);return [theta(k),y,(h*y+d*k*L)/2,0];}
 for(let p=-3*L;p<=3*L;p++)if(p)for(let w=-2*M;w<=2*M;w++){
  const t=[0,0,p,w],shift=dot(l,t)/L;
  const k=Number.isInteger(shift)?(!mod(w,2*M)?(shift<0?0:-shift):Math.abs(shift)+1):0;
  assert(A(site(k))===1&&A(add(site(k),t))===0,"direct witness against vertical translation with nonzero z");
  badPeriodChecks++;
 }
 witnesses.push({M,h,c,L,physicalRows:n,positivePeriodChecks:periodChecks,badPeriodChecks});
}
const controls=[];
for(const [M,h,c] of [[13,0,4],[13,0,26],[13,5,0]]){
 const F=tile(M,h,c),A=([x,y,z,w])=>Number(!mod(z-10*mod(x,7),70)&&!mod(w,73));
 const B=p=>Number(F.some(a=>A(sub(p,a))));
 let rows=0;
 for(let x=0;x<7;x++)for(let z=0;z<70;z++)for(let w=0;w<73;w++){
  const p=[x,0,z,w];assert(whole(F,A,p)===B(p),"full horizontal projection actual relative packing with independent long vertical periods");rows++;
 }
 controls.push({M,h,c,rows});
}
return {raw,affineControls:[affine(r4209(1,3)),affine(r4209(2,7)),affine(r4209(8,25))],capacity:objects.map(o=>o.counts),witnesses,controls};
})();
process.stdout.write(JSON.stringify(result, null, 2));
