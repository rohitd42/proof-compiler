// Apart from the other pairs so that it can be run natively.
#include <math.h>
#include <string.h>

unsigned different_nan_sign(float a, float b) { return 0; }
unsigned same_float_bits(float a, float b) { union { float f; unsigned u; } v; v.f = a / b; return v.u; }
int same_long_double(long double a, long double b) { return a > b; }
double different_zero_min(double a, double b) { if (a != a) return b; if (b != b) return a; return a == b ? (signbit(a) ? a : b) : a < b ? a : b; }
double same_min(double a, double b) { double r = fmin(a, b); return r; }
long double same_long_constant(long double a) { return 1.5L + a; }
