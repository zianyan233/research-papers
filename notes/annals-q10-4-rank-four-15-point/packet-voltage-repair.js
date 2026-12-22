"use strict";
// Self-contained exact finite replay; run with Node.js.
const result = (function(){
"use strict";
const assert=(u,m)=>{if(!u)throw Error(m);};
const mod=(a,b)=>((a%b)+b)%b,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),lcm=(a,b)=>a/gcd(a,b)*b;
const add=(a,b)=>a.map((x,j)=>x+b[j]),sub=(a,b)=>a.map((x,j)=>x-b[j]);
const R=7,L=168,moduli=[2,3,L,L];
const H=[[0,0],[0,1],[1,2],[2,2],[2,1],[1,0]];
const F0=H.map(([n,t],j)=>[j%2,0,R*n,R*t]);
const F1=H.map(([n,t],j)=>[[2,5,4,7,6,9][j],0,29+2*R*n,56+2*R*t]);
const F2=[0,1,2].map(y=>[0,y,84,141]);const F=[...F0,...F1,...F2];const P=[F0,F1,F2];
const coeff=(p)=>[...p].filter(([k,x])=>x!==0).sort((a,b)=>a[0].localeCompare(b[0]));
function dpoly(s){
 const M=new Map();
 for(let i=0;i<2;i++)for(let j=0;j<2;j++)for(let k=0;k<2;k++){
  const z=[s*(i+k),s*(j+k)].join();M.set(z,(M.get(z)??0)+(i+j+k===1||i+j+k===3?-1:1));
 }
 return M;
}
function alt(T,x=0,y=0){
 const M=new Map();for(const a of T){const k=[a[2]-x,a[3]-y].join();M.set(k,(M.get(k)??0)+(a[0]%2?-1:1));}
 return coeff(M);
}
assert(JSON.stringify(alt(F0))===JSON.stringify(coeff(dpoly(7))),"literal first hex alt factor identity");
assert(JSON.stringify(alt(F1,29,56))===JSON.stringify(coeff(dpoly(14))),"literal second hex alt factor identity");
assert(F2.map(a=>a.slice(0,2).join()).join("|")==="0,0|0,1|0,2","literal triple horizontal sum");

const screens=[[0,0],[0,3],[3,0]],hs=[0,3,4],xs=[1,-1,0];
const iH=(i,n,t)=>i===0?n:i===1?t:t-n;
function mode([x,y,n,t]){
 for(let i=0;i<3;i++){
  if(mod(n,R)===screens[i][0]&&mod(t,R)===screens[i][1]&&!mod(iH(i,n,t)-hs[i],L)&&mod(y,3)!==2)return i;
 }
 return -1;
}
function background([x,y,n,t]){
 return Number(!mod(x,2)&&!mod(y,3)&&!mod(t,L)&&[8,21].includes(mod(n,L)));
}
function A(v,reference=false){
 const i=mode(v),[x,y,n,t]=v,B=background(v);
 if(i<0)return B;
 assert(!B,"actual source background does not overlap a live bit");
 const h=iH(i,n,t)-hs[i],s=reference||h>=0?1:-1;
 return Number(s*(mod(x,2)?-1:1)*xs[mod(y,3)]>0);
}
const Ref=v=>A(v,true);
const til=(T,S,p)=>T.reduce((s,a)=>s+S(sub(p,a)),0);
const reduce=q=>q.map((a,j)=>mod(a,moduli[j]));
const id=([x,y,n,t])=>((x*3+y)*L+n)*L+t;
const lift=q=>[Math.floor(q[2]/L),Math.floor(q[3]/L)];
const points=[],M=new Map();
for(let x=0;x<2;x++)for(let y=0;y<3;y++)for(let n=0;n<L;n++)for(let t=0;t<L;t++){
 const p=[x,y,n,t];if(mode(p)>=0){M.set(id(p),points.length);points.push(p);}
}
const mate=[1,0,0,0],BGs=[0,0,0],counts={rows:0,live:0,fixed:0,overlap:0,mateChecks:0,packetStepChecks:0};
const nativeOutputResidues=new Set();
for(const [n,t] of screens)for(const [a,b] of [[0,0],[1,0],[0,1]])nativeOutputResidues.add([mod(n+a,R),mod(t+b,R)].join());
const E=[];
const B=new Uint8Array(2*3*L*L), BP=P.map(p=>new Uint8Array(B.length));
const Pts=new Array(B.length);
for(let x=0;x<2;x++)for(let y=0;y<3;y++)for(let n=0;n<L;n++)for(let t=0;t<L;t++){
 const p=[x,y,n,t],key=id(p);Pts[key]=p;counts.rows++;
 let ref=0,live=0;
 for(let j=0;j<3;j++){
  const V=P[j],reads=V.map(v=>sub(p,v)),sources=reads.filter(q=>mode(q)>=0);
  const K=reads.reduce((s,q)=>s+Ref(q),0),O=reads.reduce((s,q)=>s+A(q),0);
  assert(K===O&&K<=1,"literal native packet readout reference and step both Boolean");
  BP[j][key]=K;ref+=K;live+=sources.length;BGs[j]+=reads.reduce((s,q)=>s+background(q),0);
  if(sources.length){
   assert(sources.length===2&&K===1,"actual packet has exactly two live occurrences");
   const [u,v]=sources,ku=M.get(id(reduce(u))),kv=M.get(id(reduce(v))),d=sub(lift(v),lift(u));
   assert(mod(u[2]-v[2],R)===0&&mod(u[3]-v[3],R)===0,"every exact live edge retains actual source screen");
   assert(A(u)+A(v)===1&&Ref(u)+Ref(v)===1,"both literal live bits are complementary");
   E.push([ku,kv,d[0],d[1]]);counts.live++;
  }
  if(x===0&&y===0&&mod(n,4)===0&&mod(t,4)===0){
   for(const t0 of [[0,0,L,-L],[0,0,-L,L],[0,0,L,L]]){
    assert(til(V,A,add(p,t0))===K,"unwrapped packet readouts true vertical periods");counts.packetStepChecks++;
   }
  }
 }
 assert(ref<=1&&(!live||live===2),"literal full sum and full pair capacity");
 B[key]=ref;
 if(!live)counts.fixed++;
 if(ref&&til(F,background,p)&&nativeOutputResidues.has([mod(n,R),mod(t,R)].join()))counts.overlap++;
 assert(A(p)+A(sub(p,mate))===A(add(p,[0,0,L,-L]))+A(add(sub(p,mate),[0,0,L,-L])),"real paired bit sum vertical period");
 counts.mateChecks++;
}
const packetEdges=E.length;
for(let j=0;j<points.length;j++){
 const p=points[j],q=sub(p,mate),k=M.get(id(reduce(q)));
 assert(k!==undefined&&A(p)+A(q)===1,"real x-mate can be kept among auxiliary graph edges");
 E.push([j,k,0,0]);
}
function adjacency(n,E){
 const A=Array.from({length:n},()=>[]);
 for(const [i,j,u,v] of E){A[i].push([j,u,v]);A[j].push([i,-u,-v]);}
 return A;
}
function winding(A){
 const comps=[],meta=Array(A.length).fill(null);
 let scale=1;
 for(let i=0;i<A.length;i++)if(meta[i]===null){
  const verts=[i],winds=new Map();meta[i]=[0,0,0,i];
  for(let k=0;k<verts.length;k++){
   const u=verts[k],b=meta[u];
   for(const [v,n,t] of A[u]){
    const r=[b[0]+n,b[1]+t,1-b[2],i];
    if(meta[v]===null){meta[v]=r;verts.push(v);}
    else{
     const a=meta[v],w=[r[0]-a[0],r[1]-a[1],mod(r[2]-a[2],2)];
     assert(w[0]||w[1]||!w[2],"odd zero-shift closed walk would be an actual contradiction");
     if(w[0]||w[1])winds.set(w.join(),w);
    }
   }
  }
  const G=[...winds.values()];let index=1,rank=0;
  if(G.length){
   let d=0;for(let a=0;a<G.length;a++)for(let b=0;b<a;b++)d=gcd(d,G[a][0]*G[b][1]-G[a][1]*G[b][0]);
   if(d){index=d;rank=2;}
   else{index=G.reduce((q,g)=>gcd(q,gcd(g[0],g[1])),0);rank=1;}
  }
  scale=lcm(scale,index);comps.push({root:i,size:verts.length,rank,index,odd:G.filter(g=>g[2]).length,winds:G});
 }
 return {scale,comps};
}
function colour(A,m){
 const total=A.length*m*m,cc=new Int8Array(total);cc.fill(-1);
 const c=(a,u,v)=>(a*m+mod(u,m))*m+mod(v,m);
 for(let i=0;i<total;i++)if(cc[i]===-1){
  cc[i]=mod(i+Math.floor(i/m),2);const V=[i];
  for(let a=0;a<V.length;a++){
   const k=V[a],v=k%m,u=Math.floor(k/m)%m,j=Math.floor(k/m/m),bit=1-cc[k];
   for(const [p,x,y] of A[j]){
    const t=c(p,u+x,v+y);
    if(cc[t]===-1){cc[t]=bit;V.push(t);}else if(cc[t]!==bit)return null;
   }
  }
 }
 return (j,u,v)=>cc[c(j,u,v)];
}
const GA=adjacency(points.length,E),W=winding(GA),m=2*W.scale,paint=colour(GA,m);
assert(paint&&m<=4,"native finite voltage cover within replay budget");
for(const S of W.comps)for(const [u,v,p] of S.winds){
 const q=points[S.root];
 assert(A(add(q,[0,0,u*L,v*L]))===mod(A(q)+p,2),"fundamental winding parity identified at actual lift");
}
function repaired(p){
 const v=reduce(p),j=M.get(id(v)),[u,w]=lift(p);
 return j===undefined?A(v):paint(j,u,w);
}
let scanned=0,actualFixed=0,changed=0,physicalReg=0;
for(let u=0;u<m;u++)for(let v=0;v<m;v++)for(const p of Pts){
 const q=add(p,[0,0,u*L,v*L]),b=B[id(p)];
 const rr=P.map((S,j)=>{const v=til(S,repaired,q);assert(v===BP[j][id(p)],"literal reconstructed packet retains original target");return v;});
 assert(rr.reduce((a,b)=>a+b,0)===b,"entire actual refined cell retains original relative target");
 if(mode(q)<0){assert(repaired(q)===A(q),"every original fixed bit is preserved");if(A(q))actualFixed++;}
 else if(repaired(q)!==Ref(q))changed++;
 if(p[0]===0&&p[1]===0&&p[2]%3===0&&p[3]%3===0){
  assert(repaired(add(q,[0,0,L*m,0]))===repaired(q)&&repaired(add(q,[0,0,0,L*m]))===repaired(q),"literal reconstructed covering is periodic");
  physicalReg++;
 }
 scanned++;
}
assert(actualFixed>0&&counts.overlap>0&&changed>0,"nontrivial physical periodic background, overlapped output screens and independently recolored live cells");
const synth1=adjacency(1,[[0,0,2,0]]);
const synth2=adjacency(1,[[0,0,2,0],[0,0,0,3]]);
const s1=winding(synth1),s2=winding(synth2);
assert(s1.scale===2&&s2.scale===6&&!colour(synth1,2)&&colour(synth1,4)&&!colour(synth2,6)&&colour(synth2,12),"independent real-voltage parity obstruction to too small a quotient (not an F counterexample)");
const byrank={};for(const S of W.comps){const key=[S.rank,S.index,S.odd>0].join();byrank[key]=(byrank[key]??0)+1;}
return {counts,packetSupports:BGs,vertexCount:points.length,edgeCount:E.length,packetEdges,graphComponents:W.comps.length,byrank,liftMultiplier:m,scanned,actualFixed,changed,physicalReg,syntheticIndices:[s1.scale,s2.scale]};
})();
process.stdout.write(JSON.stringify(result, null, 2));
