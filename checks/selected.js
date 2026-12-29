function testProducts() {
  const close=(a,b)=>{if(!(Math.abs(a-b)<2e-10*(1+Math.abs(b))))throw Error([a,b])};
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const factors=[2,3,5,7];
  let trials=0, matches=0;
  for(let n=1;n<=4;n++) for(let trial=1;trial<=6;trial++){
    let f=[[1,1]],u=[[1,1]],normal=1,info=0,lr=0,lg=0,primitive=0;
    for(let i=0;i<n;i++){
      const p=factors[i],b=(1+(trial+2*i)%6)/10,c=Math.sqrt(1-2*b*b);
      const v=(trial+i+1)/13, d=1+v*v+4*v*b*c;
      f=f.flatMap(([m,y])=>[b,c,b].map((x,j)=>[m*p**j,y*x]));
      u=u.flatMap(([m,y])=>[[m,y],[m*p,y*v]]);
      normal*=d;
      const outside=2*((1+v*v)*b*b+v*b*c)/d;
      info-=outside*Math.log(b*b)+(1-outside)*Math.log(c*c);
      lr+=(v*v+2*v*b*c)*Math.log(p)/d;
      lg+=v*v*Math.log(p)/d;
      primitive+=2*v*b*c*Math.log(p)/d;
    }
    const buckets=new Map();
    for(let [m,y] of f)for(let [r,z] of u){
      if(!buckets.has(m*r))buckets.set(m*r,[]);
      buckets.get(m*r).push([y*z,-2*Math.log(y),r,m]);
    }
    let mass=0,H=0,P=0,G=0,Reduced=0;
    for(let list of buckets.values())
      for(let [x,h,r,m] of list)for(let [y,_,s,a] of list){
        let w=x*y,g=gcd(r,s);
        if(r/g!==a/gcd(m,a))throw Error("orientation");
        matches++;mass+=w;H+=w*h;P+=w*Math.log(r);
        G+=w*Math.log(g);Reduced+=w*Math.log(r/g);
      }
    close(mass,normal);close(H/mass,info);close(P/mass,lr);
    close(G/mass,lg);close(Reduced/mass,primitive);trials++;
  }
  return {trials,matches};
}

function testSharp() {
  let n=0,largest=0;
  for(let kappa of [1,2,3,5,9])for(let lambda of [.2,.7,1])
  for(let tau of [.3,1])for(let d of [.3,1,2])for(let t of [.5,1,3]){
    let D=Math.sqrt(2*kappa*lambda),c=tau/D;
    function discrepancy(S){
      let R=Math.exp(S),r=1-d/S,x=t*kappa*c*S/(2*D*R);
      let dx=D*R*(Math.expm1(-x)+x/r);
      let g=S-Math.log(S)+Math.log(D/(kappa*c))-.5772156649015329;
      let val=dx+kappa*c/2*((r-1)*g-r*Math.log(t));
      return Math.abs(val/(kappa*c/2)-(d*(t-1)-Math.log(t)));
    }
    largest=Math.max(largest,discrepancy(500));
    if(discrepancy(500)>0.08)throw Error("dual");
    let rstar=1/d;
    if(d*(t-1)-Math.log(t)<1-d+Math.log(d)-1e-12)throw Error("min");
    if(Math.abs(d*(rstar-1)-Math.log(rstar)-(1-d+Math.log(d)))>1e-12)
      throw Error("stationary");
    n++;
  }
  let lo=2*(Math.exp(-1.5)-Math.exp(-2)),du=Math.exp(-3)-Math.exp(-4);
  return {cases:n,largestScaledError:largest,deltaCUpper:Math.log(4)*du-lo/2};
}

function testDelta(N=100000){
  let tau=[1n],pr=[],comp=new Uint8Array(N+1);
  for(let n=1;n<N;n++){
    let s=0n;
    for(let j=1,t=1;t<=n;j++,t+=j)
      s+=BigInt((9*t-n)*(2*j+1)*(j%2?-1:1))*tau[n-t];
    if(s%BigInt(n))throw Error("nonintegral");
    tau.push(s/BigInt(n));
  }
  for(let p=2;p<=N;p++){
    if(comp[p])continue;pr.push(p);
    for(let j=p*p;j<=N;j+=p)comp[j]=1;
  }
  let checks=0,fourth=0,sixth=0;
  for(let p of pr){
    if(p*p<=N){
      if(tau[p*p-1]!==tau[p-1]**2n-BigInt(p)**11n)throw Error("Hecke");
      checks++;
    }
    let a=Number(tau[p-1])**2/p**11;
    fourth+=a*a;sixth+=a**3;
  }
  return {N,primes:pr.length,checks,fourth:fourth/pr.length,
    biasedSecond:sixth/fourth};
}

function testMellin(){
  const add=([a,b],[c,d])=>[a+c,b+d];
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
  const expi=(x,a)=>[Math.exp(x)*Math.cos(a),Math.exp(x)*Math.sin(a)];
  function phi(v){
    if(v>=1)return v-Math.log(2);
    let lo=0,hi=100;
    for(let i=0;i<60;i++){
      const m=(lo+hi)/2;
      if(m/Math.sinh(m)>v)lo=m;else hi=m;
    }
    const x=(lo+hi)/2,w=Math.exp(-2*x);
    return v/Math.cosh(x)-Math.log1p(w)-2*x*w/(1+w);
  }
  let errors=[],checks=0;
  for(let sigma of [1.2,1.5,1.7])for(let t of [0,.5,2,5,9]){
    let z=[sigma,t],zm=[sigma-1,t],m=[0,0],rhs=[0,0];
    const inv=([a,b])=>[a/(a*a+b*b),-b/(a*a+b*b)];
    m=add(inv(zm),mul([-Math.log(2),0],inv(z)));
    const h=.002;
    for(let j=0;j<=40000;j++){
      const x=j*h,w=(j===0||j===40000?1:j%2?4:2)*h/3;
      m=add(m,mul([w*phi(Math.exp(-x)),0],expi(sigma*x,t*x)));
      const v=x===0?1:x/Math.sinh(x);
      const c=w*Math.tanh(x)/Math.cosh(x);
      rhs=add(rhs,mul([c,0],expi((1-sigma)*Math.log(v),-t*Math.log(v))));
    }
    const lhs=mul(mul(z,zm),m);
    const err=Math.hypot(lhs[0]-rhs[0],lhs[1]-rhs[1]);
    if(!(err<1e-7))throw Error([sigma,t,err]);
    errors.push(err);checks++;
  }
  return {checks,maxAbsResidual:Math.max(...errors)};
}

console.log(JSON.stringify([testProducts(),testSharp(),testDelta(),testMellin()],null,2));
