// Fixed design and regression targets. Energy, potentials and rates use scale 10^8.
constexpr int N0=20, B0=4, Q0=1, G0=1, H0_p=2;
constexpr long long limitX=-128750000, limitY=-312500000, limitZ=115500000;
constexpr long long expectedE=-157150785, expectedD=113639685600LL, expectedR=11135000000LL;
constexpr int expectedCounts[] = {16671,81665,10333,600};
#include "energy.hpp"
