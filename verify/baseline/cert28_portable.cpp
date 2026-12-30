// Fixed design and regression targets. Energy, potentials and rates use scale 10^8.
constexpr int N0=28, B0=5, Q0=1, G0=2, H0_p=3;
constexpr long long limitX=-129700000, limitY=-308100000, limitZ=113000000;
constexpr long long expectedE=-157331827, expectedD=219887046848LL, expectedR=15422400000LL;
constexpr int expectedCounts[] = {19393,86357,10357,542};
#include "energy.hpp"
