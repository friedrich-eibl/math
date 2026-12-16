// g++ -O3 -std=c++17 verify.cpp -lgmpxx -lgmp -o verify
// Each line: x m y r followed by r distinct pairs a b.
// Count all representations, with multiplicity, in [x,y].
#include <gmpxx.h>
#include <iostream>
#include <sstream>
#include <string>
#include <set>
#include <utility>
using namespace std;
using Z=mpz_class;
int row=0;
void check(bool ok){
    if (!ok) { cerr<<"Verification failed on line "<<row<<endl; exit(1); }
}
Z count(const Z& T, unsigned long B){
    Z sum=0,q,h,v;
    for(unsigned long b=1;b<=B;++b){
        mpz_ui_pow_ui(v.get_mpz_t(),b,3);
        mpz_fdiv_q(q.get_mpz_t(),T.get_mpz_t(),v.get_mpz_t());
        mpz_sqrt(h.get_mpz_t(),q.get_mpz_t());
        sum+=h;
    }
    mpz_ui_pow_ui(v.get_mpz_t(),B+1,3);
    q=T/v;
    mpz_sqrt(h.get_mpz_t(),q.get_mpz_t());
    check(h.fits_ulong_p());
    unsigned long U=h.get_ui();
    for(unsigned long a=1;a<=U;++a){
        mpz_ui_pow_ui(v.get_mpz_t(),a,2);
        mpz_fdiv_q(q.get_mpz_t(),T.get_mpz_t(),v.get_mpz_t());
        mpz_root(h.get_mpz_t(),q.get_mpz_t(),3);
        sum+=h-B;
    }
    return sum;
}
int main(){
    static_assert(sizeof(unsigned long)>=8);
    string line;
    Z x,m,y,a,b,last=0;
    set<pair<Z,Z>> directions;
    int coprime=0;
    while(getline(cin,line)){
        ++row;
        istringstream in(line);
        int r;
        check(bool(in>>x>>m>>y>>r));
        check(0<x && x<m && m<y && x+y==2*m && last<y && y<=(Z(1)<<130) && r>=3);
        last=y;
        Z g=gcd(x,m);
        directions.insert({x/g,m/g});
        if(g==1 && gcd(x,y)==1) ++coprime;
        set<pair<Z,Z>> pairs;
        set<Z> values;
        for(int i=0;i<r;++i){
            check(bool(in>>a>>b) && a>0 && b>0 && pairs.insert({a,b}).second);
            values.insert(a*a*b*b*b);
        }
        string junk;
        check(!(in>>junk) && values==set<Z>{x,m,y});
        Z cutoff;
        mpz_root(cutoff.get_mpz_t(),y.get_mpz_t(),5);
        unsigned long B=3*cutoff.get_ui()/2;
        check(count(y,B)-count(x-1,B)==r);
        if(row%100==0)cerr<<"Checked "<<row<<endl;
    }
    check(cin.eof() && row>0);
    cout<<"Verified "<<row<<" distinct triples in "<<directions.size()<<" rational scaling classes, "<<coprime<<" pairwise coprime. Maximum last term "<<last<<endl;
}
