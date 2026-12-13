// Evaluate one fixed integer straight-line program separately modulo each N_e.
// Suyama sigma 6, cleared denominators. The ECM interpretation motivates the
// gates. The divisibility certificate needs no assumption on curve orders.
#include <gmp.h>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <algorithm>
#include <atomic>
#include <mutex>
#include <thread>
#include <set>
#include <chrono>
using namespace std;
using ui=unsigned long;
constexpr ui X0=31*31*31, Z0=24*24*24;
constexpr ui den=16*X0*24, neg=7*7*7*(3*31+24);
vector<int> exps;
set<pair<int,int>> grid;
mpz_t m;
atomic<unsigned> idx(0),done(0),hits(0);
mutex guard;
auto tic=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-tic).count();}
struct Point {
    mpz_t x,z;
    Point(){mpz_inits(x,z,NULL);}
    ~Point(){mpz_clears(x,z,NULL);}
    Point(const Point&)=delete;
    Point& operator=(const Point&)=delete;
    void set(const Point &p){mpz_set(x,p.x);mpz_set(z,p.z);}
    void take(Point &p){mpz_swap(x,p.x);mpz_swap(z,p.z);}
};
struct Circuit{
    int e;
    unsigned long mult;
    mpz_t n,q,a,b,c,d,f,g,h,w,prod;
    Circuit(){mpz_inits(n,q,a,b,c,d,f,g,h,w,prod,NULL);}
    ~Circuit(){mpz_clears(n,q,a,b,c,d,f,g,h,w,prod,NULL);}
    void fold(mpz_ptr v){
        mpz_fdiv_q_2exp(q,v,e);mpz_fdiv_r_2exp(v,v,e);mpz_addmul_ui(v,q,5);
        if(mpz_sizeinbase(v,2)>(unsigned)e){
            mpz_fdiv_q_2exp(q,v,e);mpz_fdiv_r_2exp(v,v,e);mpz_addmul_ui(v,q,5);
        }
        if(mpz_cmp(v,n)>=0)mpz_sub(v,v,n);
    }
    void sub(mpz_ptr v,mpz_srcptr s,mpz_srcptr t){
        mpz_sub(v,s,t);if(mpz_sgn(v)<0)mpz_add(v,v,n);
    }
    void add(mpz_ptr v,mpz_srcptr s,mpz_srcptr t){
        mpz_add(v,s,t);if(mpz_cmp(v,n)>=0)mpz_sub(v,v,n);
    }
    void mul(mpz_ptr v,mpz_srcptr s,mpz_srcptr t){
        ++mult;mpz_mul(v,s,t);fold(v);
    }
    void scale(mpz_ptr v,mpz_srcptr s,ui u){
        mpz_mul_ui(v,s,u);fold(v);
    }
    // (den*AA*BB, E*(den*BB - neg*E)), E=AA-BB.
    void twice(Point &R,const Point &P){
        add(a,P.x,P.z);sub(b,P.x,P.z);
        mul(a,a,a);mul(b,b,b);sub(c,a,b);
        scale(b,b,den);scale(d,c,neg);sub(d,b,d);
        mul(R.x,a,b);mul(R.z,c,d);
    }
    void plus(Point &R,const Point &P,const Point &Q,const Point *D){
        add(a,P.x,P.z);sub(b,P.x,P.z);add(c,Q.x,Q.z);sub(d,Q.x,Q.z);
        mul(f,a,d);mul(g,b,c);add(a,f,g);sub(b,f,g);mul(a,a,a);mul(b,b,b);
        if(D){mul(R.x,a,D->z);mul(R.z,b,D->x);}
        else {scale(R.x,a,Z0);scale(R.z,b,X0);}
    }
    void apply(int exponent,bool audit){
        e=exponent;mult=0;
        assert(e>=40 && e<=232156);
        mpz_set_ui(n,1);mpz_mul_2exp(n,n,e);mpz_sub_ui(n,n,5);
        Point P,Q,L;
        mpz_set_ui(P.x,X0);mpz_set_ui(P.z,Z0);
        twice(Q,P);
        for(int i=int(mpz_sizeinbase(m,2))-2;i>=0;--i){
            plus(L,P,Q,nullptr);
            if(mpz_tstbit(m,i)){twice(Q,Q);P.take(L);}
            else {twice(P,P);Q.take(L);}
        }
        // The complete circuit output includes the stage-one denominator.
        mpz_set(prod,P.z);
        Point baby[106],step,G,prev;
        baby[1].set(P);twice(baby[2],P);
        plus(baby[3],baby[2],P,&P);
        for(int i=5;i<=105;i+=2)plus(baby[i],baby[i-2],baby[2],&baby[i-4]);
        twice(step,baby[105]);G.set(step);
        int k=1;
        for(auto [i,j]:grid){
            while(k<i){
                if(k==1)twice(L,step);else plus(L,G,step,&prev);
                prev.take(G);G.take(L);++k;
            }
            mul(a,G.x,baby[j].z);mul(b,baby[j].x,G.z);
            sub(w,a,b);mul(prod,prod,w);
        }
        mpz_gcd(h,n,prod);
        bool found=mpz_cmp_ui(h,1)>0&&mpz_cmp(h,n)<0;
        if(found||audit||mpz_cmp(h,n)==0){
            lock_guard<mutex> lock(guard);
            if(audit)gmp_printf("%d %Zd %Zd %Zd %Zd %lu\n",e,h,P.x,P.z,prod,mult);
            else if(found){
                mpz_gcd(g,P.z,h);
                gmp_printf("%d %Zd %Zd %lu\n",e,h,g,mult);hits++;
            }else fprintf(stderr,"saturated e=%d\n",e);
            fflush(stdout);
        }
    }
};
void work(bool audit){
    Circuit c;
    for(;;){
        unsigned i=idx++;
        if(i>=exps.size())break;
        c.apply(exps[i],audit);
        unsigned k=++done;
        if(k%200==0){lock_guard<mutex> lock(guard);fprintf(stderr,"%u/%zu %u hits %.2fs\n",k,exps.size(),hits.load(),secs());}
    }
}
int main(int argc,char **argv){
    assert(argc==2||argc==3);
    int jobs=atoi(argv[1]);assert(jobs>0&&jobs<=16);
    int e;while(scanf("%d",&e)==1)exps.push_back(e);
    constexpr int B=320,T=7000;
    mpz_init_set_ui(m,1);vector<bool> comp(T+1);
    for(int p=2;p<=T;p++)if(!comp[p]){
        for(int j=p+p;j<=T;j+=p)comp[j]=true;
        if(p<=B){int r=p;while(r<=B/p)r*=p;mpz_mul_ui(m,m,r);}
        else{int k=(p+105)/210,j=abs(p-210*k);grid.emplace(k,j);}
    }
    fprintf(stderr,"seed 6 bounds %d %d scalar %zu bits grid %zu\n",B,T,mpz_sizeinbase(m,2),grid.size());
    vector<thread> threads;
    for(int i=0;i<jobs;i++)threads.emplace_back(work,argc==3);
    for(auto& t:threads)t.join();
    fprintf(stderr,"done %u/%zu %u hits %.2fs\n",done.load(),exps.size(),hits.load(),secs());
    mpz_clear(m);
}
