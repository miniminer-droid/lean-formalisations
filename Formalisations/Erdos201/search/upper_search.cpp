// Erdos Problem 201: search for sets of N integers 0 = a_0 < a_1 < ... < a_{N-1} <= W in which
// every subset without a three-term arithmetic progression has at most `target` elements.
//
//   g++ -O2 -o upper_search upper_search.cpp
//   ./upper_search N target W a
//
// (Mode `s` instead of `a` asks for Sidon subsets and is not used for this problem.)
// The examples found are checked again in Lean (Main.lean, theorems maxFree_example_*).
#include <bits/stdc++.h>
using namespace std;
int N,W,target; char mode;
vector<int> a;
// max pattern-free subset of current set via branch and bound
static int best;
vector<int> cur;
bool okAdd(int x){
    int k=cur.size();
    // 3-AP check: x is the largest element (elements added in increasing order)
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
        if(cur[i]+x==2*cur[j]) return false;
    }
    if(mode=='s'){
        // Sidon: a+x = b+c  for a<b<c<x  (and APs above)
        for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int l=j+1;l<k;l++){
            if(cur[i]+x==cur[j]+cur[l]) return false;
        }
    }
    return true;
}
void rec(const vector<int>&s,int idx){
    if((int)cur.size()>best) best=cur.size();
    if(best>target) return;
    if(idx==(int)s.size()) return;
    if((int)cur.size()+(int)s.size()-idx<=best) return;
    if(okAdd(s[idx])){cur.push_back(s[idx]);rec(s,idx+1);cur.pop_back();}
    if(best>target) return;
    rec(s,idx+1);
}
int maxfree(const vector<int>&s){best=0;cur.clear();rec(s,0);return best;}
long long cnt=0;
bool found=false;
void gen(){
    if(found) return;
    int n=a.size();
    // prune: current prefix must already have maxfree <= target
    if(n>=target+1){ if(maxfree(a)>target) return; }
    if(n==N){ found=true; printf("FOUND N=%d target=%d W=%d:",N,target,W); for(int x:a)printf(" %d",x); printf("\n"); return; }
    int lo=a.back()+1;
    for(int x=lo;x<=W-(N-1-n);x++){ a.push_back(x); gen(); a.pop_back(); if(found) return; }
}
int main(int argc,char**argv){
    N=atoi(argv[1]); target=atoi(argv[2]); W=atoi(argv[3]); mode=argc>4?argv[4][0]:'a';
    a={0}; gen();
    if(!found) printf("none N=%d target=%d W=%d\n",N,target,W);
}
