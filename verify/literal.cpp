#include <bits/stdc++.h>
#ifdef NDEBUG
#error Run this verifier with assertions enabled.
#endif
using namespace std;
using Mask = uint32_t;

struct Graph {
    int size;
    vector<bitset<512>> edges;
    explicit Graph(int order):size(order),edges(order){assert(order>=0&&order<=512);}
    explicit Graph(const string& name) {
        ifstream input(name, ios::binary); string text; getline(input,text);
        assert(input && input.peek()==EOF && text.size()>4 && text[0]=='~' && text[1]!='~');
        for(char value:text) assert(value>=63 && value<=126);
        size=((text[1]-63)<<12)|((text[2]-63)<<6)|(text[3]-63);
        int total=size*(size-1)/2; assert(size>=63 && size<=512 && text.size()==4+(total+5)/6);
        edges.resize(size); int offset=0;
        for(int last=1;last<size;++last) for(int first=0;first<last;++first,++offset)
            if((text[4+offset/6]-63)>>(5-offset%6)&1) {edges[first].set(last); edges[last].set(first);}
        while(offset%6) {assert(!((text[4+offset/6]-63)>>(5-offset%6)&1));++offset;}
    }
    bool red() const {
        bool triangle=false;
        for(int last=0;last<size;++last) for(int first=0;first<last;++first) if(edges[first][last]) {
            auto shared=edges[first]&edges[last];
            for(int mid=0;mid<first;++mid) if(shared[mid]) {triangle=true;if((shared&edges[mid]).any())throw runtime_error("red 4-clique");}
        }
        assert(triangle); return true;
    }
};

struct Reader {
    const Graph& graph;
    const int depth,width=21;
    const Mask all=(1u<<21)-1;
    vector<Mask> same,future,normal,states;
    vector<array<int,21>> automorphisms;
    vector<pair<Mask,Mask>> options;
    vector<pair<int,vector<Mask>>> queries;
    set<Mask> digits;
    vector<vector<vector<pair<int,int>>>> steps;

    Reader(const Graph& source,int blocks):graph(source),depth(blocks),same(21),future(21),normal(1<<21,UINT32_MAX){
        int core=width*depth; assert(depth>=2 && graph.size>=core && graph.size-core<32);
        for(int first=0;first<width;++first)for(int last=0;last<width;++last){
            if(!graph.edges[first][last])same[first]|=1u<<last;
            if(!graph.edges[first][width+last])future[first]|=1u<<last;
        }
        for(int first=0;first<core;++first)for(int last=first+1;last<core;++last)
            if(bool((first/width==last/width?same:future)[first%width]>>(last%width)&1)==graph.edges[first][last])throw runtime_error("unsupported: nonstationary core matrix");
        for(int factor:{1,4,16}) for(int shift=0;shift<width;shift+=3){
            array<int,21> perm; for(int label=0;label<width;++label)perm[label]=(factor*label+shift)%width;
            assert(set<int>(perm.begin(),perm.end()).size()==width);
            auto image=[&](int vertex){return vertex>=core?vertex:width*(vertex/width)+perm[vertex%width];};
            for(int last=1;last<graph.size;++last)for(int first=0;first<last;++first)
                assert(graph.edges[first][last]==graph.edges[image(first)][image(last)]);
            automorphisms.push_back(perm);
        }
        auto layer=[&](auto&& self,Mask pool,Mask chosen,Mask later)->void{
            options.emplace_back(chosen,later);
            while(pool){int bit=__builtin_ctz(pool);pool&=pool-1;self(self,pool&same[bit],chosen|(1u<<bit),later&future[bit]);}
        }; layer(layer,all,0,all);
        vector<vector<Mask>> avoids(graph.size-core,vector<Mask>(depth));
        vector<Mask> wing(graph.size-core);
        for(int idx=0;idx<graph.size-core;++idx){
            for(int site=0;site<core;++site)if(!graph.edges[core+idx][site])avoids[idx][site/width]|=1u<<(site%width);
            for(int other=0;other<graph.size-core;++other)if(!graph.edges[core+idx][core+other])wing[idx]|=1u<<other;
        }
        auto wings=[&](auto&& self,Mask pool,vector<Mask> allowed,int count)->void{
            queries.emplace_back(count,allowed);digits.insert(allowed.begin(),allowed.end());
            while(pool){int bit=__builtin_ctz(pool);pool&=pool-1;auto next=allowed;
                for(int pos=0;pos<depth;++pos)next[pos]&=avoids[bit][pos];self(self,pool&wing[bit],move(next),count+1);}
        }; wings(wings,(1u<<(graph.size-core))-1,vector<Mask>(depth,all),0);
    }
    int identify(Mask word){
        if(normal[word]!=UINT32_MAX)return normal[word];
        int idx=states.size();states.push_back(word);
        for(auto perm:automorphisms){Mask image=0;
            for(Mask rest=word;rest;rest&=rest-1)image|=1u<<perm[__builtin_ctz(rest)];
            assert(normal[image]==UINT32_MAX || normal[image]==unsigned(idx));normal[image]=idx;}
        return idx;
    }
    int blue(){
        assert(identify(all)==0);map<Mask,int> symbol;for(Mask digit:digits){int idx=symbol.size();symbol[digit]=idx;}
        for(size_t idx=0;idx<states.size();++idx){Mask state=states[idx];vector<vector<pair<int,int>>> row;
            for(Mask digit:digits){map<int,int> best;for(auto [chosen,later]:options)if(!(chosen&~(digit&state))){
                    int next=identify(state&later);best[next]=max(best[next],__builtin_popcount(chosen));}
                row.emplace_back(best.begin(),best.end());}steps.push_back(move(row));}
        vector<vector<unsigned char>> answers(1,vector<unsigned char>(states.size(),0));map<pair<int,int>,int> ids;
        int maximum=0;
        for(auto& [count,allowed]:queries){int tail=0;
            for(auto pos=allowed.rbegin();pos!=allowed.rend();++pos){int digit=symbol.at(*pos);
                if(!*pos)continue;
                auto [entry,fresh]=ids.emplace(make_pair(digit,tail),answers.size());
                if(fresh){vector<unsigned char> result(states.size());for(size_t state=0;state<states.size();++state){
                    int best=0;for(auto [next,gain]:steps[state][digit])best=max(best,gain+answers[tail][next]);assert(best<256);result[state]=best;}
                    answers.push_back(move(result));}tail=entry->second;}
            maximum=max(maximum,count+answers[tail][0]);}
        cout<<options.size()<<" local choices, "<<states.size()<<" reachable orbit states, "<<queries.size()<<" quiet wing sets, "<<answers.size()<<" suffix tables; ";return maximum;
    }
};

int main(int argc,char** argv){try{assert(argc==4);Graph graph(argv[1]);assert(graph.red());Reader reader(graph,stoi(argv[2]));int maxBlue=reader.blue();
    cout<<"N="<<graph.size<<" omega=3 alpha="<<maxBlue<<endl;if(maxBlue!=stoi(argv[3]))throw runtime_error("wrong independence number");return 0;
    }catch(const runtime_error& error){cerr<<"literal: "<<error.what()<<'\n';return 1;}}
