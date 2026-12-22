"use strict";
// Self-contained exact finite replay; run with Node.js.
const result = (function(){
"use strict";
const assert=(q,m)=>{if(!q)throw Error(m);},mod=(a,b)=>((a%b)+b)%b;
const data=[[0,0,0,0,0,0],[0,0,2,0,0,0],[0,0,4,0,0,0],
 [1,0,0,0,0,0],[1,0,2,0,0,0],[1,0,4,0,0,2],
 [2,1,0,0,0,0],[2,1,3,0,0,0],[2,1,0,1,0,0],[2,1,3,1,0,0],
 [3,2,0,0,0,0],[3,2,3,0,0,0],[3,2,0,1,0,0],[3,2,2,0,2,0],[3,2,4,0,4,0]];
const rank1=data.map(a=>a.slice());rank1[5]=[1,0,10,0,0,0];
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const prim=a=>{let g=a.reduce((s,x)=>gcd(s,x),0n);return g?a.map(x=>x/(a.find(v=>v)<0n?-g:g)):a;};
const appendRow=(a,b,j)=>prim(a.map((x,k)=>x*b[j]-a[j]*b[k]));
function scan(V,k){
 const pv=a=>a.slice(0,k).findIndex(v=>v),zero=a=>a.every(v=>!v),U=V.map(a=>a.map(BigInt));
 const rs=(R,a)=>{a=prim(a);for(const v of R)if(a[pv(v)])a=appendRow(a,v,pv(v));return a;};
 const app=(R,a)=>{a=rs(R,a);const j=pv(a);return R.map(v=>v[j]?appendRow(v,a,j):v).concat([a]).sort((a,b)=>pv(a)-pv(b));};
 const nodes=Array(k+1).fill(0),seen=new Set(),L=new Map(),leaves=[];
 const diff=(a,b)=>a.map((u,i)=>u-b[i]);
 function go(R){
  const key=R.map(v=>v.join()).join("|");if(seen.has(key))return;seen.add(key);nodes[R.length]++;
  const c=[];
  for(let i=0;i<U.length;i++){const j=c.findIndex(d=>zero(rs(R,diff(U[i],U[d[0]]))));if(j<0)c.push([i]);else c[j].push(i);}
  const p=c.find(a=>a.length===1);
  if(!p){leaves.push({R:R.map(a=>a.map(Number)),classes:c});return;}
  for(const a of c)if(a!==p){
   const b=rs(R,diff(U[p[0]],U[a[0]]));
   if(pv(b)>=0)go(app(R,b));
   else{
    const q=prim(b.slice(k));if(q.slice(1).some(x=>x))L.set(q.join(),q);
   }
  }
 }
 go([]);
 return {nodes,lines:[...L.values()].map(a=>a.map(Number)),leaves};
}
const z0=scan(rank1.map(a=>a.slice(0,3)),2),z1=scan(data.map(a=>a.slice(0,3)),2);
assert(!z0.leaves.length&&z1.leaves.length===1&&z1.leaves[0].R.flat().join()==="1,0,0,0,1,0","normalized pure z slope leaves");
const one=scan(rank1.map(a=>a.slice(0,5)),3),specialOne=[...new Set(one.lines.filter(([d,e])=>e&&-d%e===0&&-d/e>=1).map(([d,e])=>-d/e))].sort((a,b)=>a-b);
assert(one.leaves.length===1&&one.leaves[0].R.flat().join()==="1,0,0,1,-4,0,1,0,-1,6,0,0,1,0,0","generic rank-one oblique direction");
const rankOneCases=specialOne.map(m=>({m,leaves:scan(rank1.map(([x,y,z,w,a])=>[x,y,z,w+a*m]),3).leaves}));
for(const r of rankOneCases){
 const e=r.leaves.map(k=>k.R.flat().join());
 assert(e.includes([1,0,0,1-4*r.m,0,1,0,6*r.m-1,0,0,1,0].join()),"persistent rank-one line");
 assert(r.m===1?e.length===2&&e.includes("1,0,0,2,0,1,0,-1,0,0,1,0"):e.length===1,"only rank-one isolated additional line");
}
const generic=scan(data,3),finite=new Set(),infinite=[];
assert(generic.leaves.length===0,"generic w-normal rank-two pairs forbidden");
for(const row of generic.lines){
 const [d,e,f]=row,A=e+2*f,B=f,C=-d-e-3*f;
 if(A===0||B===0||A*B<0){
  if(!A&&!B){assert(C!==0,"nonzero affine condition");continue;}
  if(!A){if(C%B===0&&C/B>=0)infinite.push({row,A,B,C});}
  else if(!B){if(C%A===0&&C/A>=0)infinite.push({row,A,B,C});}
  else if(C%Number(gcd(BigInt(A),BigInt(B)))===0)infinite.push({row,A,B,C});
  continue;
 }
 if(C*A<0)continue;
 for(let a=0;a<=Math.abs(C/A);a++){
  const k=(C-A*a)/B;if(Number.isInteger(k)&&k>=0)finite.add([1+a,3+2*a+k].join());
 }
}
function line(q){
 const {A,B,C}=q;
 if(!A)return [1,3+C/B,1,2];
 if(!B)return [1+C/A,3+2*C/A,0,1];
 const g=Number(gcd(BigInt(A),BigInt(B))),d=Math.abs(B/g),e=Math.abs(A/g);
 let a=0;while((C-A*a)%B)a++;
 assert(a<d,"primitive affine ray base");
 let b=(C-A*a)/B;if(b<0){const u=Math.ceil(-b/e);a+=u*d;b+=u*e;}
 return [1+a,3+2*a+b,d,2*d+e];
}
assert(generic.lines.length===1119&&infinite.length===104&&finite.size===24,"complete generic affine branch conditions");
const allPoints=new Set(finite),raySummary=[];
for(const q of infinite){
 const [m,n,u,v]=line(q),R=scan(data.map(([x,y,z,w,a,b])=>[x,y,z,w+a*m+b*n,a*u+b*v]),3);
 assert(!R.leaves.length,"no generic oblique projection on any feasible parameter ray");
 for(const [a,b] of R.lines)if(b&&(-a)%b===0&&-a/b>=0)allPoints.add([m-u*a/b,n-v*a/b].join());
 raySummary.push({line:q.row,base:[m,n],direction:[u,v],nodes:R.nodes,conditions:R.lines.length});
}
assert(allPoints.size===239,"finite special parameter set exhaustive after rays");
const exceptions=[];
for(const k of allPoints){
 const [m,n]=k.split(",").map(Number),R=scan(data.map(([x,y,z,w,a,b])=>[x,y,z,w+a*m+b*n]),3);
 if(R.leaves.length)exceptions.push({m,n,leaves:R.leaves});
}
assert(exceptions.length===2&&exceptions[0].m===1&&exceptions[0].n===3&&exceptions[1].m===2&&exceptions[1].n===5,"only two oblique residual rank-two parameters");
assert(exceptions[0].leaves[0].R.flat().join()==="1,0,0,2,0,1,0,-2,0,0,1,1"&&exceptions[1].leaves[0].R.flat().join()==="1,0,0,6,0,1,0,-6,0,0,1,1","literal oblique slopes at both isolated pairs");

const XY=[[0,0],[1,0],[2,1],[3,2]],col=z=>mod(2*z,3),color=(x,w)=>mod(2*x+w,3);
const mk=(m,n)=>[[[0,0],[2,0],[4,0]],n?[[0,0],[2,0],[4,2*n]]:[[0,0],[2,0],[10,0]],[[0,0],[3,0],[0,1],[3,1]],[[0,0],[3,0],[0,1],[2,2*m],[4,4*m]]];
const read=(H,A,x,y,z,w)=>H.reduce((a,E,j)=>a+E.reduce((b,[u,v])=>b+A(x-XY[j][0],y-XY[j][1],z-u,w-v),0),0);
const fixtures=[];
for(const [m,n,d,pal] of [[8,25,0,[0,2]],[11,34,1,[1,2]],[3,10,0,[1,0]],[4,0,1,[0,2]]]){
 const H=mk(m,n),ro=(z,w)=>(mod(z,2)^mod(w,2))===d;
 function src(x,y,z,w,g){return Number(!mod(x,4)&&ro(z,w)&&col(z)===pal[mod(w,2)^g(x,y)]);}
 const a=(x,y,z,w)=>src(x,y,z,w,(x,y)=>Number(x>=0&&y>=0)),b=(x,y,z,w)=>src(x,y,z,w,()=>0);
 const B=(x,y,z,w)=>{const k=mod(x,4);return Number(k<2?ro(z,w):k===2?pal.includes(col(z)):ro(z,w)||pal.includes(col(z)));};
 const signed=(x,y,z,w)=>Number(z>=0)*[1,-1,0][color(x,w)];
 const pos=(x,y,z,w)=>Number(z>=0&&color(x,w)===0);
 let native=0,repair=0,line=0,capacity=0;
 for(let x=-6;x<=8;x++)for(let y=-4;y<=4;y++)for(let z=-7;z<=14;z++)for(let w=-10;w<=12;w++){
  const t=B(x,y,z,w);assert(read(H,a,x,y,z,w)===t,"new native family actual original full target");native++;
  assert(read(H,b,x,y,z,w)===t,"whole native repair retains actual periodic target");repair++;
  if(n&&mod(m,3)===2&&mod(n,3)===1){
   assert(read(H,signed,x,y,z,w)===0,"new ray member genuine unrestricted signed colour line");line++;
   if(z>=0){
    let q=0;H.forEach((E,k)=>E.forEach(([u,v])=>{if(!u)q+=pos(x-XY[k][0],y-XY[k][1],z,w-v);}));
    assert(q===2,"literal F_0 twofold capacity in the new ray");
    capacity++;
   }
  }
 }
 fixtures.push({m,n,d,pal,native,repair,line,capacity});
}
return {rankTwo:{genericNodes:generic.nodes,lines:generic.lines.length,infinite:raySummary,finite:[...finite],special:[...allPoints],exceptions,zeroW:z1},rankOne:{zeroW:z0,generic:one.nodes,genericConditions:one.lines.length,special:specialOne, cases:rankOneCases},fixtures};
})();
process.stdout.write(JSON.stringify(result, null, 2));
