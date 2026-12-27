/* The bounds m of the faces from the other numbers of the certificates and the tables: maxima over the active nodes. No header and no library is needed.
   raw layout of a block with R rows, N points, E edges, H faces (as in the text of row_steps): w 2N, n0 3E, n 2E, q 2E, b 2E, m 5H, grid H columns of R bytes. */
typedef long long i64; typedef unsigned char u8;
#define NEG (-(1LL << 60))
static i64 col(const u8 *p, int R, int c, int k, int r, int nb) { i64 v = 0; for (int i = 0; i < nb; i++) v |= (i64)p[(i64)(i * c + k) * R + r] << (8 * i); return v; }
static i64 zz(i64 x) { return x & 1 ? -(x / 2 + 1) : x / 2; }
/* the largest power 2^h[r], h at most 30, that divides all bounds of the row r */
void powers(int H, int R, const u8 *m, u8 *h) { for (int r = 0; r < R; r++) { i64 o = 1LL << 30; for (int f = 0; f < H; f++) o |= col(m, R, H, f, r, 5); int k = 0; while (!(o >> k & 1)) k++; h[r] = k; } }
/* T: 8 numbers for every node of a level (A, N, Q, X: lower, upper), lo and hi: active range of the edge, in 1/1024; the bound of a row is rounded up to a multiple of 2^h[r] */
int bounds(int N, int E, int H, int R, const u8 *ed, const u8 *F, const u8 *raw, const u8 *h, const short *slab, const int *L, const int *P, const int **T, const int **lo, const int **hi, u8 *out) {
  const u8 *w = raw, *n0 = w + 2LL * N * R, *nn = n0 + 3LL * E * R, *qq = nn + 2LL * E * R, *bb = qq + 2LL * E * R, *kk = bb + 2LL * E * R; /* without m */
  int id[64][64];
  for (int e = 0; e < E; e++) id[ed[2 * e]][ed[2 * e + 1]] = id[ed[2 * e + 1]][ed[2 * e]] = e;
  for (int r = 0; r < R; r++) for (int f = 0; f < H; f++) {
    int k = kk[(i64)f * R + r], l = L[k], p = P[k], wd = p + 1; const int *t0 = T[k], *l0 = lo[k], *h0 = hi[k]; i64 y[3][6], am = 0, best = NEG;
    for (int j = 0; j < 3; j++) {
      int u = F[3 * f + j], v = F[3 * f + (j + 1) % 3], e = id[u][v]; const short *s = slab + 2 * ((i64)r * E + e);
      y[j][0] = s[0]; y[j][1] = s[1]; y[j][2] = zz(col(w, R, N, u, r, 2)) + zz(col(w, R, N, v, r, 2)) + zz(col(n0, R, E, e, r, 3)); y[j][3] = col(nn, R, E, e, r, 2); y[j][4] = zz(col(qq, R, E, e, r, 2));
      y[j][5] = zz(col(bb, R, E, e, r, 2)); if (u > v) y[j][5] = -y[j][5];
      for (int c = 2; c < 6; c++) am += y[j][c] < 0 ? -y[j][c] : y[j][c];
    }
    for (int i = 0; i <= l; i++) {
      i64 s[3][160]; int a0 = wd, a1 = -1, b0 = wd, b1 = -1, any[3] = {0, 0, 0};
      for (int j = 0; j < 3; j++) for (int a = 0; a < wd; a++) {
        i64 v = NEG; int at = i * wd + a;
        if (h0[at] >= y[j][0] && l0[at] <= y[j][1]) { const int *t = t0 + 8 * at; v = 0; for (int c = 0; c < 4; c++) v += y[j][2 + c] * t[2 * c + (y[j][2 + c] >= 0)]; any[j] = 1; if (j == 0) { if (a < a0) a0 = a; a1 = a; } if (j == 1) { if (a < b0) b0 = a; b1 = a; } }
        s[j][j < 2 ? a : p - a] = v;
      }
      if (!(any[0] && any[1] && any[2])) continue;
      for (int a = a0; a <= a1; a++) { i64 u = s[0][a]; if (u == NEG) continue; const i64 *x = s[1], *q = s[2] + a; int e = b1 < p - a ? b1 : p - a; i64 m = 2 * NEG; for (int b = b0; b <= e; b++) { i64 v = x[b] + q[b]; m = v > m ? v : m; } if (m > NEG / 2 && u + m > best) best = u + m; }
    }
    if (best < -262144 * am) best = -262144 * am;
    best = (best + (1LL << 34) + (1LL << h[r]) - 1) >> h[r] << h[r]; /* rounded up to a multiple of 2^h */ if (best < 0 || best >= 1LL << 40) return r + 1;
    for (int i = 0; i < 5; i++) out[(i64)(i * H + f) * R + r] = best >> (8 * i) & 255;
  }
  return 0;
}
