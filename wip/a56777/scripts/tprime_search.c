/* Exhaustive search for the target T' of TWO_LENSES_2026-12-01.md, section 4.
 *
 * For every odd n in [lo, hi) with m = n + 12 such that
 *     omega(n) <= 2, omega(m) <= 2, Omega(n) >= 3, Omega(m) >= 3
 * (omega = number of distinct primes, Omega = number of prime factors with multiplicity)
 * the program prints one line if phi(m) = phi(n) + 12:
 *
 *     PHI  n m factorization(n) | factorization(m)   sigma(m)-sigma(n)   [BOTH if that is 12]
 *
 * and counts the pairs with sigma(m) = sigma(n) + 12 alone.  T' says that no line is marked BOTH.
 *
 * Method: segmented sieve over the odd numbers, keeping for each one the unfactored part,
 * phi, sigma, omega and Omega.
 *
 * Build:  gcc -O2 -o tprime_search tprime_search.c -lm
 * Run:    ./tprime_search 1 100000000000        (lo hi)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef unsigned long long u64;
typedef __uint128_t u128;

#define SEG (1u << 20)          /* odd numbers per segment */

static u64 *rem_, *phi_;
static u128 *sig_;
static unsigned char *om_, *Om_;

static void factor_print(u64 n) {
    int first = 1;
    for (u64 p = 3; p * p <= n; p += 2) {
        int e = 0;
        while (n % p == 0) { n /= p; e++; }
        if (e) { printf("%s%llu^%d", first ? "" : "*", p, e); first = 0; }
    }
    if (n > 1) printf("%s%llu^1", first ? "" : "*", n);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s lo hi\n", argv[0]); return 2; }
    u64 lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
    if (lo < 3) lo = 3;
    if (lo % 2 == 0) lo++;
    u64 lim = (u64)sqrtl((long double)(hi + 12)) + 2;
    /* odd primes up to lim */
    char *comp = calloc(lim + 1, 1);
    u64 *pr = malloc(sizeof(u64) * (lim / 2 + 10)); size_t np = 0;
    for (u64 i = 3; i <= lim; i += 2) {
        if (!comp[i]) { pr[np++] = i; for (u64 j = i * i; j <= lim; j += 2 * i) comp[j] = 1; }
    }
    free(comp);
    size_t cap = SEG + 16;
    rem_ = malloc(sizeof(u64) * cap); phi_ = malloc(sizeof(u64) * cap);
    sig_ = malloc(sizeof(u128) * cap); om_ = malloc(cap); Om_ = malloc(cap);
    u64 n_phi = 0, n_sig = 0, n_both = 0, n_pairs = 0;
    /* carry of the last 6 odd numbers of the previous segment (n and n + 12 are 6 odd steps apart) */
    u64 c_phi[6]; u128 c_sig[6]; unsigned char c_om[6], c_Om[6]; int have_carry = 0;
    for (u64 base = lo; base < hi + 12; base += 2ull * SEG) {
        size_t len = SEG;
        if (base + 2ull * len > hi + 12 + 2) len = (size_t)((hi + 12 + 2 - base + 1) / 2);
        for (size_t i = 0; i < len; i++) { rem_[i] = base + 2 * i; phi_[i] = 1; sig_[i] = 1; om_[i] = 0; Om_[i] = 0; }
        u64 top = base + 2 * (len - 1);
        for (size_t k = 0; k < np; k++) {
            u64 p = pr[k];
            if (p * p > top) break;
            u64 first = ((base + p - 1) / p) * p;
            if (first % 2 == 0) first += p;
            for (u64 x = first; x <= top; x += 2 * p) {
                size_t i = (size_t)((x - base) / 2);
                u64 r = rem_[i]; int e = 0; u64 pe = 1; u128 s = 1;
                while (r % p == 0) { r /= p; e++; pe *= p; s += pe; }
                rem_[i] = r; om_[i]++; Om_[i] += e;
                phi_[i] *= (pe / p) * (p - 1);
                sig_[i] *= s;
            }
        }
        for (size_t i = 0; i < len; i++) {
            if (rem_[i] > 1) { om_[i]++; Om_[i]++; phi_[i] *= rem_[i] - 1; sig_[i] *= (u128)rem_[i] + 1; }
        }
        /* pairs (n, n + 12): index distance 6 */
        for (size_t i = 0; i < len; i++) {
            u64 m = base + 2 * i;
            u64 n; u64 phn; u128 sgn; unsigned char on, On;
            if (i >= 6) { n = m - 12; phn = phi_[i - 6]; sgn = sig_[i - 6]; on = om_[i - 6]; On = Om_[i - 6]; }
            else if (have_carry) { n = m - 12; phn = c_phi[i]; sgn = c_sig[i]; on = c_om[i]; On = c_Om[i]; }
            else continue;
            if (n < lo || n >= hi) continue;
            if (on > 2 || om_[i] > 2 || On < 3 || Om_[i] < 3) continue;
            n_pairs++;
            int fphi = (phi_[i] == phn + 12), fsig = (sig_[i] == sgn + 12);
            if (fsig) n_sig++;
            if (fphi) {
                n_phi++;
                long long ds = (long long)(sig_[i] - sgn);
                printf("PHI %llu %llu ", n, m); factor_print(n); printf(" | "); factor_print(m);
                printf("  dsigma=%lld%s\n", ds, fsig ? "  BOTH" : "");
                if (fsig) n_both++;
            }
        }
        if (len >= 6) {
            for (int j = 0; j < 6; j++) { c_phi[j] = phi_[len - 6 + j]; c_sig[j] = sig_[len - 6 + j]; c_om[j] = om_[len - 6 + j]; c_Om[j] = Om_[len - 6 + j]; }
            have_carry = 1;
        } else have_carry = 0;
    }
    printf("RANGE [%llu, %llu): pairs with both shapes = %llu, phi-jump = %llu, sigma-jump = %llu, both = %llu\n",
           lo, hi, n_pairs, n_phi, n_sig, n_both);
    return 0;
}
