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

const F=[[0,0,0,0],[3,9,0,6],[4,0,1,0],[1,0,1,6],[2,0,2,0],[5,0,2,6],[0,0,3,1],[4,1,3,7],[0,2,3,13],[4,0,4,1],[2,1,4,7],[4,2,4,13],[2,0,5,1],[0,1,5,7],[2,2,5,13]];
const J=F.map(([x,y,n,t],i)=>[x,i===1?3:y,n,n<3?3*t/2:1+3*(t-1)/2]);
const phi=[0,0,1,0],psi=[0,0,0,1],eta=[0,-9,-9,1];
const a1=[0,-2,0,3],b1=[0,-5,0,9],c1=[0,1,0,8],d1=[0,1,0,1];
const a2=[0,-3,0,1],b2=[0,-8,0,3],c2=[0,1,0,2],d2=[0,10,0,1];
function detN(A){return A.length===1?A[0][0]:A[0].reduce((s,x,j)=>s+(j%2?-1:1)*x*detN(A.slice(1).map(r=>r.filter((_,k)=>j!==k))),0);}
function isunit(A){
 return new Set(A.map(pkey)).size===15&&detN([A[11],A[10],A[6],A[3]])===-1;
}
const f1=branchAudit(F),f2=branchAudit(J),i1=determinantAudit(F),i2=determinantAudit(J);
assert(isunit(F)&&isunit(J),"actual physical lattice is primitive and rank four");
assert(affine(F)[1]===18&&affine(J)[1]===18,"literal F cannot be a 3 by 5 direct Minkowski product");
assert(!f1.pure.length&&!f2.pure.length,"all nonzero terminal directions accumulated");
assert(sorted(f1.tails.map(o=>o.normal))===sorted([phi,psi,a1,b1,c1,d1])&&sorted(i1.leaks)===sorted([phi,psi,a1,b1,c1,d1]),"two exact independent rational projections on F");
assert(sorted(f2.tails.map(o=>o.normal))===sorted([phi,psi,eta,a2,b2,c2,d2])&&sorted(i2.leaks)===sorted([phi,psi,eta,a2,b2,c2,d2]),"two exact independent rational projections on J");
const labels=[[6,9,12],[8,11,14]],hasGroup=(C,J)=>C.some(X=>pkey(X)===pkey(J));
for(const [A,U] of [[F,f1],[J,f2]])for(const leaf of U.tails.filter(o=>!pkey(o.normal).startsWith("0,0")&&pkey(o.normal)!==pkey(eta))){
 assert(hasGroup(leaf.classes,[3,5])&&labels.some(L=>hasGroup(leaf.classes,L)),"isolated pair and untouched A-type cube triple in every excluded direction");
 const d=sub(A[5],A[3]);
 assert(d[0]===4&&!d[1]&&d[2]===1&&!d[3],"literal X^4N forced −1");
}
const rep=(function(){
 const a=[];for(let j=0;j<18;j++){
  const v=Array(18).fill(0);v[j]=1;
  for(let k=17;k>=6;k--){v[k-3]+=v[k];v[k-6]-=v[k];v[k]=0;}
  a.push(v.slice(0,6));
 }return a;
})();
const sum=(Q)=>Q.reduce((u,i)=>add(u,rep[mod(i,18)]),Array(6).fill(0));
function cyclo(A,l,phase){
 const C=Object.values(partition(A,l));
 return C.every(S=>is0(sum(S.map(j=>dot(A[j],phase)))));
}
const root=x=>mod(x,18)===6||mod(x,18)===12;
const rows=[];
for(const [V,R,k,third] of [[F,6,9,false],[J,9,3,true]]){
 let pn=0,pt=0,pq=0;
 for(let x=0;x<18;x++)for(let y=0;y<18;y++)for(let a=0;a<18;a++){
  const n0=cyclo(V,phi,[x,y,0,a]),t0=cyclo(V,psi,[x,y,a,0]);
  const n1=x===9&&root(y)&&mod(R*a,18)===0;
  const t1=mod(6*x,18)===0&&root(4*x+a)&&mod(k*y,18)===0;
  assert(n0===n1&&t0===t1,"literal zero-bin cyclotomic character equality");
  if(n0)pn++;if(t0)pt++;
  if(third){const q0=cyclo(V,eta,[x,y,a,0]);assert(q0===(x===9&&root(y)&&a===0),"third actual tilted free character");if(q0)pq++;}
 }
 rows.push({R,k,pn,pt,pq});
}
for(let x=0;x<18;x++)for(let n=0;n<18;n++)if(is0(sum([0,4*x+n])))assert(!is0(sum([0,4*x+n,2*x+2*n])),"pair/untouched triple contradiction");
const zeta=[1,-1,0],G=([x,y])=>(mod(x,2)?-1:1)*zeta[mod(y,3)],K=([x])=>zeta[mod(x,3)];
const step=k=>k<0?-1:1,const1=k=>1,words=[step,k=>mod(k,2)?-1:1,k=>k===0?-1:1,k=>-step(k)];
const aN=(p,L,R,s)=>Number(!mod(p[2],L)&&!mod(p[3],R)&&s(p[2]/L)*G(p)>0);
const aT=(p,L,s)=>Number(!mod(p[3]-3,L)&&s((p[3]-3)/L)*K(p)>0);
const aU=(p,s)=>{const u=dot(eta,p);return Number(!mod(u-6,54)&&s((u-6)/54)*G(p)>0);};
const direct=(V,A,p)=>V.reduce((z,a)=>z+A(sub(p,a)),0);
const nB=(p,L,R)=>{
 const [x,y,n,t]=p,j=mod(n,L);
 return Number(j<3?!mod(t,R)&&mod(y,3)!==2:j<6&&mod(t,R)===1);
};
const tB=(p,L,R)=>Number([3,3+R,4,4+R,4+2*R].includes(mod(p[3],L)));
const uB=p=>{
 const r=mod(dot(eta,p)-6,54),j=mod(p[1],3);
 return Number([0,45,36].includes(r)?j!==2:[28,19,10].includes(r));
};
const A=(p,g=step,h=step)=>aN(p,18,6,g)+aT(p,18,h);
const BA=p=>nB(p,18,6)+tB(p,18,6);
const C=(p,g=step,h=step,k=step)=>aN(p,27,9,g)+aT(p,27,h)+aU(p,k);
const BC=p=>nB(p,27,9)+tB(p,27,9)+uB(p);
let literalF=0,literalJ=0,typeRows=0;
for(let x=-2;x<=3;x++)for(let y=-2;y<=4;y++)for(let n=-20;n<=21;n++)for(let t=-23;t<=25;t++){
 const p=[x,y,n,t],b=BA(p);assert(b<=1&&A(p)<=1,"two native actual Boolean sources and targets");
 assert(direct(F,q=>A(q,const1,const1),p)===b,"literal reference output agrees with explicit periodic B");
 for(const g of words)for(const h of words){
  assert(direct(F,q=>A(q,g,h),p)===b,"literal two independent native progressions");literalF++;
 }
 if(x<0&&mod(y,2)===0){
  assert(direct(F,q=>aN(q,18,6,step)-aN(q,18,6,const1),p)===0,"actual n-mode independent");
  assert(direct(F,q=>aT(q,18,step)-aT(q,18,const1),p)===0,"actual t-mode independent");typeRows+=2;
 }
}
for(let x=-1;x<=4;x++)for(let y=-2;y<=3;y++)for(let n=-24;n<=25;n++)for(let t=-27;t<=29;t++){
 const p=[x,y,n,t],b=BC(p);assert(b<=1&&C(p)<=1,"third true Boolean mode in same source and target");
 assert(direct(J,q=>C(q,const1,const1,const1),p)===b,"three exact reference masks, independent target form");
 for(let j=0;j<words.length;j++){
  assert(direct(J,q=>C(q,words[j],words[(j+1)%4],words[(j+3)%4]),p)===b,"literal three-way coexistence");literalJ++;
 }
 if(x===0&&y===0){
  assert(direct(J,q=>aU(q,step)-aU(q,const1),p)===0,"third true independent slice");typeRows++;
 }
}
const cut=(v,r,P)=>r+mod(v-r,P);
const Zcut=(A,r,P)=>(p)=>{
 const [x,y,n,t]=p,n1=cut(n,r,P);return A([x,y,n1,t+n-n1]);
};
const Ncut=(A,r,P)=>(p)=>{const [x,y,n,t]=p;return A([x,y,cut(n,r,P),t]);};
const Wcut=(A,r,P)=>(p)=>{const [x,y,n,t]=p;return A([x,y,n,cut(t,r,P)]);};
const row=[0,0,0,3],controls={literalRow:row,original:direct(F,A,row),physicalOrdered:direct(F,Wcut(Zcut(A,0,18),0,18),row),reverse:direct(F,Zcut(Wcut(A,0,18),0,18),row),repaired:direct(F,Wcut(Ncut(A,0,18),0,18),row)};
assert(controls.original===1&&controls.physicalOrdered===2&&controls.reverse===1&&controls.repaired===1,"same literal row loses exact coverage under independent physical copies");
const bad=F.map((p,i)=>[i,Wcut(Zcut(A,0,18),0,18)(sub(row,p))]).filter(o=>o[1]).map(o=>o[0]);assert(pkey(bad)==="0,4","identify the two actual physical source reads");
let windows=0,adaptedRows=0,periodRejects=0;
for(const r of [-53,-28,-1,0,1,15,22,59])for(const s of [-80,-21,-1,0,2,11,22,60])for(let p=18;p<=108;p+=18)for(let q=18;q<=108;q+=18){
 const t=cut(3,s,q),k=Math.ceil((3-t)/p),pt=[0,0,r+p*k,t];
 assert(BA(pt)===1&&direct(F,A,pt)===1&&direct(F,Wcut(Zcut(A,r,p),s,q),pt)===2,"constructive failure for arbitrary physical cut phases and true positive period widths");windows++;
}
for(let x=0;x<6;x++)for(let y=0;y<3;y++)for(let n=-2;n<=19;n++)for(let t=-2;t<=19;t++){
 const pt=[x,y,n,t],a=Wcut(Ncut(A,0,18),0,18);
 assert(direct(F,a,pt)===BA(pt)&&direct(F,Zcut(Wcut(A,0,18),0,18),pt)===BA(pt),"adapted joint copy and commuting reference check");
 assert(a(pt)===Wcut(Ncut(A,0,18),0,18)(add(pt,[0,0,18,0]))&&a(pt)===a(add(pt,[0,0,0,18])),"literal adapted output carries the two actual primitive periods");adaptedRows++;
}
for(let p=-54;p<=54;p++)for(let q=-54;q<=54;q++){
 if(!p&&!q)continue;
 let bad=false;
 if(!mod(p,18)&&!mod(q,18)){
  const lp=p/18,lq=q/18;
  if(lp){const k=lp>0?-lp:0,b=[0,0,18*k,0];assert(A(b)!==A(add(b,[0,0,p,q])),"live n step");bad=true;}
  else if(lq){const k=lq>0?-lq:0,b=[0,0,0,3+18*k];assert(A(b)!==A(add(b,[0,0,p,q])),"live tilted t step");bad=true;}
 }else{
  for(const n of [-18,0,18])for(const t of [-15,-12,0,3,6,18,21])for(const x of [0,1,2])for(const y of [0,1,2]){
   const b=[x,y,n,t];if(A(b)!==A(add(b,[0,0,p,q])))bad=true;
  }
 }
 assert(bad,"no tested nonzero true vertical translation");periodRejects++;
}
const heights=[phi,psi,eta],verts=[[0,-27,27,0],[0,3,0,27],[0,-6,0,0]];
for(let j=0;j<3;j++)for(let i=0;i<3;i++)assert((i===j)===(dot(heights[i],verts[j])>0)&& (i===j||dot(heights[i],verts[j])===0),"actual three-way independent dual period vectors");
function cutPhysical(B,i){const v=verts[i],k=dot(heights[i],v);return q=>B(sub(q,v.map(a=>a*Math.floor(dot(heights[i],q)/k))));}
const orders=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
let adaptedThree=0;
for(const order of orders){
 const P=order.reduce((A,i)=>cutPhysical(A,i),C);
 for(let x=0;x<6;x++)for(let y=-1;y<=2;y++)for(let n=-4;n<=5;n++)for(let t=-5;t<=6;t++){
  const q=[x,y,n,t],m=P(q);
  assert(m===C(q,const1,const1,const1)&&direct(J,P,q)===BC(q),"all three physical dual copies preserve true J target");
  for(const v of verts)assert(P(add(q,v))===m&&BC(add(q,v))===BC(q),"actual noncollinear three-copy periods");
  adaptedThree++;
 }
}
return {F,J,physicalF:F.map(([x,y,n,t])=>[x,y,n,n+t]),literalRankMinor:-1,affine:[affine(F),affine(J)],projections:[f1,f2,i1,i2],cyclotomic:rows,literalF,literalJ,typeRows,controls,doubleSourceLabels:bad,windows,adaptedRows,periodRejects,threePhysicalPeriods:verts,adaptedThree};
})();
process.stdout.write(JSON.stringify(result, null, 2));
