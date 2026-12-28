"use strict";
const B=10n**18n, T=1n<<19n;
function sum(x,k){
  if(k===0)return x*(B-x);
  const a=x*x/B;
  return sum(a,k-1)+sum(2n*x-a,k-1);
}
const [l,c,r]=[1028n,1029n,1030n].map(i=>sum(i*(B/20000n),19));
const gap=l+r-2n*c,den=T*B*B;
if((gap-76n*T*B)*10n**13n<=167n*den)throw Error("bad midpoint");
console.log(l,c,r,gap,den);
