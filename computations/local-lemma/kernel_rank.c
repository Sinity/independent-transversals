/* Section 7: rank of the conditions, modulo 32749. Spaces of dimension 4, n factors; usage: kernel_rank n r_12 r_13 ... (rank for each pair, at most 2 here).
   The paper: ./kernel_rank 5 2 2 2 2 2 2 2 2 2 2   gives rank 1024 of 1024. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define P 32749
static int M[1300][1024];
static long pw(long b,int e){long r=1;for(;e;e>>=1,b=b*b%P)if(e&1)r=r*b%P;return r;}
int main(int c,char**v){int n=atoi(v[1]);int ranks[10];int np=n*(n-1)/2;for(int i=0;i<np;i++)ranks[i]=atoi(v[2+i]);srand(7);
int N=1<<(2*n),row=0,p=0;
for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,p++)for(int s=0;s<ranks[p];s++){int z[4];for(int a=0;a<4;a++)z[a]=1+rand()%(P-1);
 for(int o=0;o<N;o++){if((o>>(2*i)&3)||(o>>(2*j)&3))continue; for(int a=0;a<4;a++)M[row][o|a<<(2*i)|((a+s)&3)<<(2*j)]=z[a];row++;}}
int r=0;for(int c2=0;c2<N;c2++){int k=r;while(k<row&&!M[k][c2])k++;if(k==row)continue;if(k!=r){static int t[1024];memcpy(t,M[k],sizeof t);memcpy(M[k],M[r],sizeof t);memcpy(M[r],t,sizeof t);}
long iv=pw(M[r][c2],P-2);for(int k=r+1;k<row;k++)if(M[k][c2]){long f=M[k][c2]*iv%P;for(int q=c2;q<N;q++)M[k][q]=(M[k][q]+(P-f)*M[r][q])%P;}r++;}
printf("n=%d rows=%d rank=%d kernel=%d\n",n,row,r,N-r);}
