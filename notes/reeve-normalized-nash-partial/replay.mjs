#!/usr/bin/env node
// Exact finite control replay for graded toric Nash charts, characteristic zero.
// Run: node replay.mjs
// Only replays listed small controls. It does not certify the unbounded grammar.
function main(print) {
  const zero = [0n,0n,0n];
  const abs = x => x < 0n ? -x : x;
  function gcd(a,b) {
    a=abs(a); b=abs(b);
    while (b) [a,b]=[b,a%b];
    return a;
  }
  const key = p => p.join(",");
  const dot = (a,b) => a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
  const cross = (a,b) => [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
  const det = (a,b,c) => dot(a,cross(b,c));
  const sub = (a,b) => a.map((x,i)=>x-b[i]);
  const uniq = a => [...new Map(a.map(p=>[key(p),p])).values()];
  const sg = x => x<0n ? -1 : x>0n ? 1 : 0;
  function primitive(p) {
    const d = gcd(gcd(p[0],p[1]),p[2]);
    return d ? p.map(v=>v/d) : zero;
  }
  const neg = p => p.map(v=>-v);
  const ray = p => primitive(p[2]<0n ? neg(p) : p);
  function pairs(a,f) {
    for (let i=0;i<a.length;i++) for (let j=i+1;j<a.length;j++) f(a[i],a[j]);
  }
  function triples(a,f) {
    for (let i=0;i<a.length;i++)
      for (let j=i+1;j<a.length;j++)
        for (let k=j+1;k<a.length;k++) f(a[i],a[j],a[k]);
  }
  function hull(points) {
    const a = uniq(points).sort((p,q) => sg(p[0]*q[2]-q[0]*p[2]) || sg(p[1]*q[2]-q[1]*p[2]));
    if (a.length<3) return [];
    const half = a => {
      const out=[];
      for (const p of a) {
        while (out.length>=2 && det(out.at(-2),out.at(-1),p)<=0n) out.pop();
        out.push(p);
      }
      return out.slice(0,-1);
    };
    const out=half(a).concat(half([...a].reverse()));
    return out.length<3 ? [] : out;
  }
  // Inequalities a*x + b*y <= c. A section vertex is encoded as the primitive
  // lattice vector (X,Y,Z), Z>0, representing (X/Z,Y/Z).
  function section(rows) {
    const out=[];
    pairs(rows,(a,b)=>{
      const p=ray(cross([a[0],a[1],-a[2]],[b[0],b[1],-b[2]]));
      if (p[2]>0n && rows.every(r=>r[0]*p[0]+r[1]*p[1]<=r[2]*p[2])) out.push(p);
    });
    return hull(out);
  }
  function clip(poly,normal) {
    const out=[];
    for (let i=0;i<poly.length;i++) {
      const p=poly[i], q=poly[(i+1)%poly.length];
      const a=dot(p,normal), b=dot(q,normal);
      if (a<=0n) out.push(p);
      if ((a<0n && b>0n) || (a>0n && b<0n)) {
        out.push(ray(p.map((x,j)=>b*x-a*q[j])));
      }
    }
    return hull(out);
  }
  function dualRays(poly) {
    const out=[];
    pairs(poly,(a,b)=>{
      const q=primitive(cross(a,b));
      if (q.every(x=>x===0n)) return;
      if (poly.every(p=>dot(p,q)>=0n)) out.push(q);
      else if (poly.every(p=>dot(p,q)<=0n)) out.push(neg(q));
    });
    return uniq(out);
  }
  function hilbert(poly) {
    const rays=dualRays(poly), cand=[...rays];
    // The union of cones on independent triples of rays covers the dual cone.
    // Primitive rays and lattice points in their half-open parallelepipeds
    // generate its semigroup. Summand tests below remove every reducible point.
    triples(rays,(a,b,c)=>{
      const d=det(a,b,c);
      if (!d) return;
      const sign=d>0n?1n:-1n;
      const bound=(i,f)=>f(a[i])+f(b[i])+f(c[i]);
      const min=x=>x<0n?x:0n, max=x=>x>0n?x:0n;
      for(let x=bound(0,min);x<=bound(0,max);x++)
        for(let y=bound(1,min);y<=bound(1,max);y++)
          for(let z=bound(2,min);z<=bound(2,max);z++) {
            if (!(x||y||z)) continue;
            const p=[x,y,z];
            const t=[det(p,b,c),det(a,p,c),det(a,b,p)];
            if(t.every(v=>sign*v>=0n && sign*v<abs(d))) cand.push(p);
          }
    });
    const grading=poly.reduce((s,p)=>s.map((x,i)=>x+p[i]),zero);
    const ordered=uniq(cand).sort((a,b)=>sg(dot(grading,a)-dot(grading,b)));
    const basis=[];
    for (const p of ordered) {
      if (!basis.some(q=>poly.every(r=>dot(r,sub(p,q))>=0n))) basis.push(p);
    }
    return basis;
  }
  function chartCells(poly) {
    const H=hilbert(poly), sums=[];
    triples(H,(a,b,c)=>{
      if(det(a,b,c)) sums.push(a.map((x,i)=>x+b[i]+c[i]));
    });
    const exponents=uniq(sums), cells=[];
    for (const s of exponents) {
      let C=poly;
      for (const t of exponents) {
        if (s===t) continue;
        C=clip(C,sub(s,t));
        if(!C.length) break;
      }
      if(C.length) cells.push(C);
    }
    return cells;
  }
  const sig=poly=>poly.map(key).sort().join(";");
  const lowX = [-1n,0n,0n], lowY = [0n,-1n,0n];
  function rpoly(b,l) {
    return section([lowX,[2n,0n,b+1n],[-1n,-2n,-l],[1n,2n,2n*b],[2n,2n,2n*b+1n]]);
  }
  function box(cap2,h) {
    return [lowX,lowY,[2n,0n,cap2],[0n,1n,h]];
  }
  function ppoly(k) {
    return section([...box(2n*k-1n,2n*k),[1n,2n,5n*k-1n]]);
  }
  function check(ok,message) {
    if(!ok) throw Error(message);
  }
  const results={R:[],P:[]};
  for(const b of [5n,7n,9n,11n,13n,15n]) for(const l of [0n,1n]) {
    const k=(b-1n)/4n;
    const T=b%4n===3n ? section(box(2n*k,2n*k+1n))
      : l===0n ? section(box(2n*k-1n,2n*k)) : ppoly(k);
    const target=sig(T);
    const fan=chartCells(rpoly(b,l));
    const map=cell=>cell.map(([x,y,z])=>[x-z,b*z-x-y,z]);
    const matches=fan.filter(cell=>sig(map(cell))===target).length;
    check(matches===1,"R chart mismatch: b="+b+", floor="+l);
    results.R.push({b:Number(b),floor:Number(l),charts:fan.length,matchingCharts:matches});
  }
  function qpoly(k) {
    return section([...box(k,k),[2n,2n,3n*k-1n]]);
  }
  const expected=[3,6,8,8,8];
  for(let i=0;i<expected.length;i++) {
    const k=BigInt(i+1), fan=chartCells(ppoly(k));
    check(fan.length===expected[i],"P chart count mismatch: k="+k);
    const row={k:Number(k),charts:fan.length};
    if(k>=3n) {
      const target=sig(qpoly(k));
      const matches=fan.filter(cell=>sig(cell.map(([x,y,z])=>[x,y-k*z,z]))===target).length;
      check(matches===1,"P-to-Q chart mismatch: k="+k);
      row.matchingQCharts=matches;
    }
    results.P.push(row);
  }
  // One fixed corner type of the stable P fan, after an integral reflection.
  const corner=section([...box(1n,0n).slice(0,3),[0n,2n,1n],[1n,-2n,0n]]);
  const cornerFan=chartCells(corner);
  const smooth=cornerFan.filter(C=>C.length===3 && abs(det(C[0],C[1],C[2]))===1n).length;
  check(cornerFan.length===4 && smooth===4,"fixed corner certificate mismatch");
  results.fixedCorner={charts:cornerFan.length,unimodularCharts:smooth};
  print(JSON.stringify(results,null,2));
}
main(x => console.log(x));
