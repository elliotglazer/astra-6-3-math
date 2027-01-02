// g++ -std=c++17 -O2 rows.cpp -o rows
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint32_t;
using Table = std::vector<std::vector<Word>>;
constexpr Word size20 = 1u << 20;

void require(bool test) {
    if (!test) throw std::runtime_error("invalid row or count");
}

// Column 1 has offset zero. Each nonzero output indexes an earlier row.
Table generate() {
    Table p(size20);
    for (Word i = 1; i <= size20; ++i) p[0].push_back(i % size20);
    for (Word a = size20-1; a; --a) {
        auto &r = p[a];
        r.push_back((a+1) % size20);
        while (r.back()) {
            const auto &s = p.at(r.back());
            require(!s.empty() && r.size() < size20);
            r.push_back(s.at(a % s.size()));
        }
    }
    return p;
}

// Independently check the cyclic successor equations, including wraparound.
// Uniqueness follows by induction down the row indices, then up the columns.
void verify(const Table &p) {
    require(p.size() == size20 && p[0].size() == size20);
    for (Word b = 0; b < size20; ++b) require(p[0][b] == (b+1)%size20);
    for (Word a = 1; a < size20; ++a) {
        const auto &r = p[a];
        require(!r.empty() && size20 % r.size() == 0);
        require(r.front() == (a+1)%size20 && r.back() == 0);
        Word prev = a;
        for (Word b = 0; b < r.size(); ++b) {
            Word x = r[b];
            if (b+1 < r.size()) require(prev < x && x < size20);
            const auto &s = p.at(x);
            require(!s.empty());
            require(s.at(a % s.size()) == r[(b+1) % r.size()]);
            prev = x;
        }
    }
}

int main() {
    auto p = generate();
    p.back().front() = 1;
    bool rejected = false;
    try { verify(p); } catch (const std::runtime_error &) { rejected = true; }
    require(rejected);
    p.back().front() = 0;
    verify(p);
    std::cout << "A20 verified, corrupted row rejected\n";
    auto period = [&](Word d, Word y, Word t) {
        return p.at(size20 - (1u << (d+t)) + (1u << d) - 1 - y).size();
    };
    Word exceptions = 0, max_big = 0;
    std::cout << "T8 output 2 counts";
    for (Word t = 0; t <= 8; ++t) {
        Word two = 0, big = 0;
        for (Word y = 0; y < 256; ++y) {
            auto n = period(8,y,t);
            two += n == 4;
            big += n > 16;
            if (!t) exceptions += n != period(8,y,8);
        }
        max_big = std::max(max_big,big);
        std::cout << ' ' << two;
    }
    std::cout << "\nT8 max above 4 " << max_big << ", nonresets " << exceptions << '\n';
    std::cout << "T8 output <=2 counts";
    for (Word t = 0; t <= 8; ++t) {
        Word hits = 0;
        for (Word y = 0; y < 256; ++y) hits += period(8,y,t) <= 4;
        std::cout << ' ' << hits;
    }
    std::cout << "\nT16 all-ones high byte, input 0 1 4";
    for (Word t : {0u,1u,4u}) {
        Word hits = 0;
        for (Word y = 0; y < 256; ++y) hits += period(16,255*256+y,t) <= 4;
        std::cout << ' ' << hits;
    }
    std::cout << '\n';
    for (Word t = 0; t <= 4; ++t) require(period(4,5,t) == 4);
    require(period(4,0,2)==4 && period(4,13,2)==8 && period(4,3,2)==16);
    std::cout << "T4 reset and three suffixes verified\n";
    Word all = 0, low = 0, old = 0;
    for (Word a = 0; a < size20; ++a) {
        all += p[a].size() <= 4;
        if (a < 65536) {
            low += period(16,a,4) <= 4;
            old += period(16,a,0) == 4;
        }
    }
    std::cout << "A16 period 4 " << old << "\nA20 period <=4 " << all
              << "\nT16 input 4 output <=2 " << low << '\n';
}
