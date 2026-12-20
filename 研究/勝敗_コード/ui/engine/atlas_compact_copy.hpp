// 57 手目の判定表(weights/endgame/atlas_canonical_compact_e8.bin)の読み手。
#pragma once
// ONLINE ONLY: current-board extraction and one decision path. Contract: C.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <vector>
#ifdef _WIN32
#include <wchar.h>
extern "C" __declspec(dllimport) int __stdcall MultiByteToWideChar(unsigned int, unsigned long, const char*, int, wchar_t*, int);
#ifndef CP_UTF8
#define CP_UTF8 65001
#endif
static inline FILE* zs_fopen_utf8(const char* path,const char* mode){ wchar_t wp[1024],wm[8]; MultiByteToWideChar(CP_UTF8,0,path,-1,wp,1024); MultiByteToWideChar(CP_UTF8,0,mode,-1,wm,8); return _wfopen(wp,wm); }
#else
static inline FILE* zs_fopen_utf8(const char* path,const char* mode){ return std::fopen(path,mode); }
#endif
namespace earlier {
using U64=uint64_t;
struct Node { uint32_t f,lo,hi; };
static_assert(sizeof(Node)==12, "atlas node layout");
struct Geo { U64 empty; uint32_t root; std::array<uint16_t,76> residual; };
struct Atlas {
    uint32_t e;
    std::array<U64,76> lines;
    std::vector<Node> nodes;
    std::vector<Geo> geometries;
    explicit Atlas(const char* path) {
        FILE* fp=zs_fopen_utf8(path,"rb");
        if(!fp) throw std::runtime_error("cannot open atlas");
        auto read=[&](void* p,size_t n) { if(std::fread(p,1,n,fp)!=n) {std::fclose(fp); throw std::runtime_error("truncated atlas");} };
        uint32_t header[4]; read(header,sizeof header);
        if(header[0]!=0x32424451 || header[1]>10 || header[2]<3 || header[2]>100000000 || header[3]>10000000) {std::fclose(fp); throw std::runtime_error("bad header");}
        e=header[1]; read(lines.data(),608);
        nodes.resize(header[2]); read(nodes.data(),nodes.size()*12);
        for(size_t i=3;i<nodes.size();++i) if(nodes[i].f>=2048 || nodes[i].lo>=i || nodes[i].hi>=i || nodes[i].lo==nodes[i].hi) {std::fclose(fp); throw std::runtime_error("bad node");}
        geometries.resize(header[3]);
        for(auto& g:geometries) {read(&g.empty,8);read(&g.root,4);read(g.residual.data(),152); if(g.root>=nodes.size()) {std::fclose(fp);throw std::runtime_error("bad root");}}
        if(std::fgetc(fp)!=EOF) {std::fclose(fp);throw std::runtime_error("trailing data");} std::fclose(fp);
        for(size_t i=0;i<geometries.size();++i) {
            const auto& g=geometries[i];
            if(__builtin_popcountll(g.empty)!=int(e) || (i && geometries[i-1].empty>=g.empty)) throw std::runtime_error("bad geometry index");
            for(auto s:g.residual) if(s >= (1u<<e)) throw std::runtime_error("bad residual");
        }
    }
    int evaluate(U64 me,U64 you,int* tests=nullptr) const {
        U64 empty=~(me|you);
        auto it=std::lower_bound(geometries.begin(),geometries.end(),empty,[](const Geo& g,U64 e){return g.empty<e;});
        if(it==geometries.end() || it->empty!=empty) throw std::runtime_error("missing geometry");
        uint32_t id=it->root; if(tests) *tests=0;
        if(id<3) return int(id)-1;
        std::array<uint8_t,2048> q{};
        for(int j=0;j<76;++j) {
            auto s=it->residual[j];
            if(!(lines[j]&you)) q[s]=1;
            if(!(lines[j]&me)) q[1024+s]=1;
        }
        while(id>=3) { const auto& n=nodes[id]; id=q[n.f]?n.hi:n.lo; if(tests) ++*tests; }
        return int(id)-1;
    }
};
}
namespace earlier {
struct CompactGeo {U64 empty,packed;uint32_t root;};
struct CompactAtlas {
    uint32_t e;std::array<U64,76> lines;std::vector<Node> nodes;std::vector<CompactGeo> geometries;
    std::array<uint8_t,4096> pair_line;
    std::array<std::array<uint8_t,8>,64> incident{};
    std::array<uint8_t,64> incident_count{};
    explicit CompactAtlas(const char* path) {
        FILE* fp=zs_fopen_utf8(path,"rb");if(!fp)throw std::runtime_error("cannot open compact atlas");
        auto read=[&](void* p,size_t n){if(std::fread(p,1,n,fp)!=n){std::fclose(fp);throw std::runtime_error("truncated compact atlas");}};
        uint32_t h[4];read(h,16);
        if(h[0]!=0x32434451||h[1]>10||h[2]<3||h[2]>100000000||h[3]>10000000){std::fclose(fp);throw std::runtime_error("bad compact header");}
        e=h[1];read(lines.data(),608);nodes.resize(h[2]);read(nodes.data(),nodes.size()*12);
        geometries.resize(h[3]);
        for(auto& g:geometries){read(&g.empty,8);read(&g.packed,8);read(&g.root,4);}
        if(std::fgetc(fp)!=EOF){std::fclose(fp);throw std::runtime_error("compact trailing data");}std::fclose(fp);
        for(size_t i=3;i<nodes.size();++i){auto n=nodes[i];if(n.f>=2048||n.lo>=i||n.hi>=i||n.lo==n.hi)throw std::runtime_error("bad compact node");}
        for(size_t i=0;i<geometries.size();++i){auto g=geometries[i];if(g.root>=nodes.size()||__builtin_popcountll(g.empty)!=int(e)||(i&&geometries[i-1].empty>=g.empty))throw std::runtime_error("bad compact geometry");
            U64 mask=0;for(unsigned j=0;j<e;++j)mask|=U64(1)<<((g.packed>>(6*j))&63);if(mask!=g.empty)throw std::runtime_error("bad packed cells");}
        pair_line.fill(255);
        for(unsigned j=0;j<76;++j)for(int a=0;a<64;++a)if(lines[j]>>a&1){
            if(incident_count[a]>=8)throw std::runtime_error("too many incident lines");incident[a][incident_count[a]++]=uint8_t(j);
            for(int b=0;b<64;++b)if(a!=b&&(lines[j]>>b&1)){auto& index=pair_line[a*64+b];if(index!=255)throw std::runtime_error("nonunique pair line");index=uint8_t(j);}
        }
    }
    int evaluate(U64 me,U64 you,int* tests=nullptr) const {
        U64 empty=~(me|you);
        auto it=std::lower_bound(geometries.begin(),geometries.end(),empty,[](const CompactGeo& g,U64 value){return g.empty<value;});
        if(it==geometries.end()||it->empty!=empty)throw std::runtime_error("missing compact geometry");
        uint32_t id=it->root;if(tests)*tests=0;if(id<3)return int(id)-1;
        std::array<uint16_t,64> index{};
        for(unsigned i=0;i<e;++i)index[(it->packed>>(6*i))&63]=uint16_t(1<<i);
        std::array<uint8_t,2048> q{};
        for(auto line:lines){bool m=!(line&you),o=!(line&me);if(!m&&!o)continue;
            U64 rest=line&empty;unsigned s=0;while(rest){s|=index[__builtin_ctzll(rest)];rest&=rest-1;}
            if(m)q[s]=1;if(o)q[1024+s]=1;
        }
        while(id>=3){auto n=nodes[id];id=q[n.f]?n.hi:n.lo;if(tests)++*tests;}return int(id)-1;
    }
    // Only answer the actual decision questions. No future-board operations.
    int evaluate_lazy(U64 me,U64 you,int* tests=nullptr) const {
        U64 empty=~(me|you);
        auto it=std::lower_bound(geometries.begin(),geometries.end(),empty,[](const CompactGeo& g,U64 value){return g.empty<value;});
        if(it==geometries.end()||it->empty!=empty)throw std::runtime_error("missing compact geometry");
        uint32_t id=it->root;if(tests)*tests=0;
        while(id>=3){auto n=nodes[id];unsigned s=n.f%1024;bool other=n.f>=1024,yes=false;
            int first=__builtin_ctz(s),cell=int(it->packed>>(6*first)&63);s&=s-1;
            if(s){int second=int(it->packed>>(6*__builtin_ctz(s))&63);auto line=pair_line[cell*64+second];
                if(line==255)throw std::runtime_error("invalid pair feature");yes=!(lines[line]&(other?me:you));
            }else{U64 own=other?you:me,bit=U64(1)<<cell;
                for(int j=0;j<incident_count[cell];++j)if((lines[incident[cell][j]]&~own)==bit){yes=true;break;}
            }
            id=yes?n.hi:n.lo;if(tests)++*tests;
        }return int(id)-1;
    }
};
}
