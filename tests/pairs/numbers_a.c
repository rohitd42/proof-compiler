// Apart from the other pairs so that it can be run natively.
#include <math.h>
#include <string.h>

unsigned different_nan_sign(float a, float b) { float r = a / b; unsigned u; memcpy(&u, &r, 4); return r != r ? u >> 31 : 0; }
unsigned same_float_bits(float a, float b) { float r = a / b; unsigned u; memcpy(&u, &r, 4); return u; }
int same_long_double(long double a, long double b) { return -a < -b; }
double different_zero_min(double a, double b) { return fmin(a, b); }
double same_min(double a, double b) { return fmin(a, b); }
long double same_long_constant(long double a) { return a + 1.5L; }
