#include <fstream>
#ifdef NDEBUG
#error Enable assertions
#endif
ifstream in;
I records=0,nodes=0,calls=0,slices=0,positive=0,leafcount=0,loops=0;
char tag(){char c; if(!(in>>c))abort();return c;}
I num(){I v; if(!(in>>v))abort();return v;}
void eq(I v){if(num()!=v)abort();}
void audit(I l,I n,I r,I R,I s,I h,I p){
 h=min(h,root((729*n-1)/400));R=min(R,h);s=max(s,r);
 if(R<r||h<s)return;
 assert(tag()=='B');nodes++;
 for(I x:{l,n,r,R,s,h,p})eq(x);
 I P=0,H0=B;
 for(I t=l;t<=n;t++){
  P=max(P,up(Z(B)*S(t,4),t*t));
  H0=min(H0,down(Z(B)*(t*(t-1)/2-1-G(t,r)),t*t));
 }
 eq(P);eq(H0);
 auto& E=tab(n);
 I W[8]={},raw[8]={};
 for(I j=1;j<=J;j++){
  I z=0;
  for(I i=0;i<R;i++){I a=i?R-1:h;z+=a*(l-i-2)-a*(a-1)/2+E[j][a];}
  raw[j]=z;W[j]=up(Z(B)*z,l*l);
 }
 eq(W[1]);p=max(p,H0-W[1]);
 char c;
 while((c=tag())=='I'){
  eq(p);I e=num(),st=num(),col=num(),u=num();
  assert(p<e&&e<=P&&r>=7&&st>=0&&st<=(Q==7)&&col>=1&&col<=J&&u>=0&&u<=2*n);
  records++;slices++;loops+=n-l+1;
  I mask=num();assert(0<=mask && mask<(1LL<<(6*st+col-1)));
  I cap[2][8]={};
  for(int a=0;a<=st;a++){
   I m=a?s:r;
   auto loss=[&](I t){return a||Q==5?S(t,4)-S(t,m):tri(m-2);};
   I df=0;
   for(I t=l;t<=n;t++)
    df=max(df,S(t,m)-max(0LL,up(Z(p)*t*t,B)-loss(t)));
   I forced=max(0LL,up(Z(p)*l*l,B)-loss(n));
   I bound=100000000000000LL;
   for(int i=(a==st?col:J)-1;i>=1;--i){
    if(mask & (1LL<<(6*a+i-1))){
     bound=min(bound,L(n,m,i,forced,l,df));calls++;
    }
    cap[a][i]=bound;
   }
  }
  for(I t=l;t<=n;t++){
   I left=up(Z(p)*t*t,B),right=min(S(t,4),down(Z(e)*t*t,B));
   if(left>right)continue;
   I H=tri(t-1)-1-G(t,r);
   I K=t*(t-1)*(t-2)/6-(t-1)*(t-1)/4+((u+1)*(u+1)*(u+1)+12*u*t+3*t*t+2*t)/12;
   I Y=raw[1]+(t-l)*(h+(R-1)*(R-1));
   bool good=Y+right<=H;
   for(int a=0;a<=st&&!good;a++){
    I m=a?s:r,X=a?h*(t-2)-tri(h-1):t;
    I sum=0,extra=0;
    for(int j=1;j<=(a==st?col:J);j++){
     if(2*j>m)break;
     I f=fees[m][j];
     assert(f>0&&f>=fees[m][j-1]);
     if(j>=2){
      I d=min(Y,cap[a][j-1]);sum+=d;extra+=d*(f-fees[m][j-1]);
     }
     I Wt=raw[j]+(t-l)*(h+(R-1)*(R-1)),Z0=K+extra+f*X;
     Y=min({Y,down(Wt+sum+(j-1)*X,j),down(Z0-u*left,f)});
     if(Y+right<=H || (Z0+(f-u)*left<f*(H+1)&&Z0+(f-u)*right<f*(H+1))){good=true;break;}
    }
   }
   if(!good){cerr<<"failed at "<<records<<" "<<t<<endl;abort();}
  }
  p=e;
 }
 if(c=='E'){assert(p>=P);leafcount++;return;}
 assert(p<P);I mid=num();
 if(c=='N'){assert(l<=mid&&mid<n);audit(l,mid,r,R,s,h,p);audit(mid+1,n,r,R,s,h,p);}
 else if(c=='R'){assert(r<=mid&&mid<R);audit(l,n,r,mid,s,h,p);audit(l,n,mid+1,R,s,h,p);}
 else{assert(c=='S'&&Q==7&&s<=mid&&mid<h);audit(l,n,r,R,s,mid,p);audit(l,n,r,R,mid+1,h,p);}
}
int main(int argc,char**argv){
 assert(argc==2);in.open(argv[1]);init();
 I stop=Q==7?1000:14400;
 for(I x=Q==7?820:1000;x<stop;){
  assert(tag()=='G');eq(x);I y=num();assert(x<=y&&y<stop);audit(x,y,4,162,4,162,0);x=y+1;
 }
 in>>ws;assert(in.eof());
 cout<<records<<" price intervals, "<<loops<<" scalar orders, "<<nodes<<" nodes, "<<leafcount<<" leaves, "<<slices<<" board subranges, "<<calls<<" L calls"<<endl;
}
