// Independent interpreter for the plain arithmetic program on one common modulus.
#include <gmp.h>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cassert>
#include <fstream>
using namespace std;
struct Op {char op;int i,j;};
int main(int argc,char **argv){
    assert(argc==3 || argc==4);
    ifstream f(argv[1]);
    assert(f.good());
    int top=atoi(argv[2]);assert(top>=1000 && top<=1000000);
    vector<Op> ops;Op g;
    while(f>>g.op>>g.i>>g.j){
        assert(g.i>=0 && g.j>=0 && g.i<int(ops.size())+2 && g.j<int(ops.size())+2);
        assert(g.op=='+'||g.op=='-'||g.op=='*');
        ops.push_back(g);
    }
    vector<bool> comp(top+1);
    vector<int> primes;
    mpz_t M;mpz_init_set_ui(M,1);
    for(int p=2;p<=top;p++)if(!comp[p]){
        for(int q=p+p;q<=top;q+=p)comp[q]=true;
        primes.push_back(p);mpz_mul_ui(M,M,p);
    }
    if(argc==4)mpz_fac_ui(M,top);
    auto vals=new mpz_t[ops.size()+2];
    vector<int> count(ops.size()+2);
    for(auto [op,i,j]:ops){count[i]++;count[j]++;}
    mpz_init_set_ui(vals[0],1);mpz_init_set_ui(vals[1],2);
    int k=2;
    for(auto [op,i,j]:ops){
        mpz_init(vals[k]);
        if(op=='+')mpz_add(vals[k],vals[i],vals[j]);
        if(op=='-')mpz_sub(vals[k],vals[i],vals[j]);
        if(op=='*')mpz_mul(vals[k],vals[i],vals[j]);
        mpz_mod(vals[k],vals[k],M);
        if(argc==4 && k+4>=int(ops.size()+1)){
            int stage=k+4-int(ops.size()+1);
            printf("j=%d zero modulo %d! = %d\n",stage,top,mpz_sgn(vals[k])==0);
            assert((mpz_sgn(vals[k])==0)==(stage==4));
        }
        if(!--count[i])mpz_clear(vals[i]);
        if(!--count[j])mpz_clear(vals[j]);
        k++;
    }
    if(argc==3){printf("p,residue\n");
    for(int p:primes)printf("%d,%lu\n",p,mpz_fdiv_ui(vals[k-1],p));
    }
    mpz_clear(vals[k-1]);delete[] vals;mpz_clear(M);
}
