/* Stage U2, comparison (d) on the CPU: SHA-256 with the sequence of ShaKat.lean (pshufb, palignr,
   pblendw, paddd, sha256rnds2, sha256msg1, sha256msg2; no pshufd), checked against FIPS 180-4
   known answers. gcc -O1 -msha -msse4.1 -o sha_hw sha_hw.c && ./sha_hw */
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const uint32_t K[64] = {
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
static const uint32_t H0[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f,
  0x9b05688c, 0x1f83d9ab, 0x5be0cd19};

static void sha256(const uint8_t *msg, size_t n, char out[65]) {
  size_t len = ((n + 8) / 64 + 1) * 64;
  uint8_t *b = calloc(len, 1);
  memcpy(b, msg, n);
  b[n] = 0x80;
  for (int j = 0; j < 8; j++) b[len - 1 - j] = (uint8_t)(((uint64_t)n * 8) >> (8 * j));
  const __m128i BSWAP = _mm_set_epi64x(0x0c0d0e0f08090a0bULL, 0x0405060700010203ULL);
  const __m128i REV = _mm_set_epi64x(0x0302010007060504ULL, 0x0b0a09080f0e0d0cULL);
  __m128i x = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)H0), REV);
  __m128i y = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(H0 + 4)), REV);
  __m128i abef = _mm_blend_epi16(x, _mm_alignr_epi8(y, y, 8), 0x0f);
  __m128i cdgh = _mm_blend_epi16(y, _mm_alignr_epi8(x, x, 8), 0xf0);
  for (size_t o = 0; o < len; o += 64) {
    __m128i a0 = abef, c0 = cdgh, m[4];
    for (int k = 0; k < 4; k++)
      m[k] = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(b + o + 16 * k)), BSWAP);
    for (int i = 0; i < 16; i++) {
      __m128i w;
      if (i >= 4) {
        __m128i t = _mm_sha256msg1_epu32(m[0], m[1]);
        t = _mm_add_epi32(t, _mm_alignr_epi8(m[3], m[2], 4));
        __m128i nw = _mm_sha256msg2_epu32(t, m[3]);
        m[0] = m[1]; m[1] = m[2]; m[2] = m[3]; m[3] = nw;
        w = m[3];
      } else {
        w = m[i];
      }
      __m128i msg = _mm_add_epi32(w, _mm_loadu_si128((const __m128i *)(K + 4 * i)));
      cdgh = _mm_sha256rnds2_epu32(cdgh, abef, msg);
      abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_alignr_epi8(msg, msg, 8));
    }
    abef = _mm_add_epi32(abef, a0);
    cdgh = _mm_add_epi32(cdgh, c0);
  }
  x = _mm_shuffle_epi8(_mm_blend_epi16(abef, _mm_alignr_epi8(cdgh, cdgh, 8), 0x0f), REV);
  y = _mm_shuffle_epi8(_mm_blend_epi16(cdgh, _mm_alignr_epi8(abef, abef, 8), 0xf0), REV);
  uint32_t h[8];
  _mm_storeu_si128((__m128i *)h, x);
  _mm_storeu_si128((__m128i *)(h + 4), y);
  for (int j = 0; j < 8; j++) sprintf(out + 8 * j, "%08x", h[j]);
  free(b);
}

int main(void) {
  struct { const char *name; size_t n; const char *want; } t[] = {
    {"abc", 3, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"},
    {"448-bit", 56, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"},
    {"empty", 0, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},
    {"million-a", 1000000, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"}};
  const char *m448 = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
  uint8_t *ma = malloc(1000000);
  memset(ma, 'a', 1000000);
  int bad = 0;
  for (int k = 0; k < 4; k++) {
    const uint8_t *msg = k == 0 ? (const uint8_t *)"abc" : k == 1 ? (const uint8_t *)m448
      : k == 2 ? (const uint8_t *)"" : ma;
    char d[65];
    sha256(msg, t[k].n, d);
    int ok = strcmp(d, t[k].want) == 0;
    bad += !ok;
    printf("%-10s %s %s\n", t[k].name, d, ok ? "ok" : "WRONG");
  }
  return bad != 0;
}
