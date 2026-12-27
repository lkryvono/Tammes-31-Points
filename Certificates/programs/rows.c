/* The numbers of the certificates (weights w of the vertices; n, q, b, n0 of the edges; numbers k of the tables) from
   their short form.

   Every number is stored as the length of its absolute value in bits, its sign, and its bits without the leading 1.
   The length, the sign and the first two further bits are written by an arithmetic coder: it needs few bits for what it
   expects. What it expects is learnt on the way from the numbers before, namely from those of the same edge or vertex in
   the certificates before and from the neighbours in the same certificate. The remaining bits have no pattern; they stand
   unchanged in a second stream.

   Two kinds of numbers are replaced by differences first:
     n0      is almost always determined by n, q and the ends of the interval of its edge;
     w and b are predicted by a linear rule from all numbers that stand before them in the same certificate. The
             coefficients (model) have 12 binary places and are stored once for each large tree.

   The same functions write (dec = 0) and read (dec = 1). Only integers are used, so the result is the same on every
   machine. No header and no library is needed. */

typedef long long i64;
typedef unsigned long long u64;
typedef unsigned int u32;
typedef unsigned char u8;

#define COLUMNS 512 /* numbers of one certificate, at most */
#define VIEWS 5     /* estimates that are combined for one decision */
#define LIMIT 250   /* after so many observations old ones are slowly forgotten */

/* an estimate for one yes-no decision: probability of yes in 1/65536, number of observations */
typedef struct {
  unsigned short p;
  u8 n, unused;
} Guess;

typedef struct {
  int dec, bad;
  u32 low, high, x;          /* interval of the arithmetic coder, and the number that is read */
  const u8 *in1, *in2;       /* streams for reading */
  u8 *out1, *out2;           /* streams for writing */
  i64 at1, end1, at2, end2;
  u64 bits;                  /* waiting bits of the second stream */
  int nbits;
  int stretch[4096];         /* p -> 256 log(p / (1 - p)), p in 1/4096 */
} Coder;

typedef struct {
  Coder c;
  int weight[8][64][VIEWS];
  Guess column[COLUMNS][32];              /* by the place in the certificate */
  Guess size[8][24][32];                  /* by the kind of number and the size of the certificate so far */
  Guess before[COLUMNS][20][32];          /* by the place and the number at this place in the certificate before */
  Guess near[8][20][20][32];              /* by the kind and two numbers near it */
  Guess columnsize[COLUMNS][24][32];
  Guess sign[COLUMNS][4], sign0[8][3];
  Guess first[8][20], first1[COLUMNS][20], second[8][20][2];
  signed char length[COLUMNS], minus[COLUMNS]; /* the certificate before */
} State;

i64 statesize(void) { return sizeof(State); }

/* 4096 / (1 + exp(-d / 256)) */
static int squash(int d) {
  static const int t[33] = {1,    2,    3,    6,    10,   16,   27,   45,   73,   120,  194,
                            310,  488,  747,  1101, 1546, 2047, 2549, 2994, 3348, 3607, 3785,
                            3901, 3975, 4024, 4050, 4068, 4079, 4085, 4089, 4092, 4093, 4094};
  if (d > 2047) return 4095;
  if (d < -2047) return 1;
  int part = d & 127;
  d = (d >> 7) + 16;
  return (t[d] * (128 - part) + t[d + 1] * part + 64) >> 7;
}

static void forget(void *g, i64 bytes) {
  Guess *p = g;
  for (i64 i = 0; i < bytes / (i64)sizeof(Guess); i++) p[i].p = 32768, p[i].n = 0;
}

/* a new triangulation: what was learnt for its edges and vertices is forgotten */
void newmap(State *s) {
  forget(s->column, sizeof s->column);
  forget(s->before, sizeof s->before);
  forget(s->columnsize, sizeof s->columnsize);
  forget(s->sign, sizeof s->sign);
  forget(s->first1, sizeof s->first1);
  for (int i = 0; i < COLUMNS; i++) s->length[i] = s->minus[i] = 0;
}

void start(State *s, int dec, const u8 *in1, i64 n1, const u8 *in2, i64 n2, u8 *out1, u8 *out2) {
  Coder *c = &s->c;
  c->dec = dec, c->bad = 0;
  c->low = 0, c->high = 0xffffffffu, c->x = 0;
  c->in1 = in1, c->in2 = in2, c->out1 = out1, c->out2 = out2;
  c->at1 = 0, c->end1 = n1, c->at2 = 0, c->end2 = n2, c->bits = 0, c->nbits = 0;
  int i = 0;
  for (int d = -2047; d <= 2047; d++)
    for (int v = squash(d); i <= v; i++) c->stretch[i] = d;
  for (; i < 4096; i++) c->stretch[i] = 2047;
  if (dec)
    for (i = 0; i < 4; i++) c->x = c->x << 8 | (c->at1 < c->end1 ? in1[c->at1++] : 0);
  for (int a = 0; a < 8; a++)
    for (int b = 0; b < 64; b++)
      for (int k = 0; k < VIEWS; k++) s->weight[a][b][k] = 65536 / 3;
  forget(s->size, sizeof s->size);
  forget(s->near, sizeof s->near);
  forget(s->sign0, sizeof s->sign0);
  forget(s->first, sizeof s->first);
  forget(s->second, sizeof s->second);
  newmap(s);
}

/* one decision with probability p / 65536 of yes */
static int arithmetic(Coder *c, int p, int yes) {
  u32 mid = c->low + (u32)(((u64)(c->high - c->low) * (u32)p) >> 16);
  if (c->dec) yes = c->x <= mid;
  if (yes) c->high = mid;
  else c->low = mid + 1;
  while (((c->low ^ c->high) & 0xff000000u) == 0) {
    if (c->dec) {
      c->x = c->x << 8 | (c->at1 < c->end1 ? c->in1[c->at1] : 0);
      if (++c->at1 > c->end1 + 8) c->bad = 1;
    } else c->out1[c->at1++] = c->high >> 24;
    c->low <<= 8;
    c->high = c->high << 8 | 255;
  }
  return yes;
}

static void learn(Guess *g, int yes) {
  static const int rate[32] = {32768, 21845, 16384, 13107, 10923, 9362, 8192, 7282, 6554, 5958, 5461,
                               5041,  4681,  4369,  4096,  3855,  3641, 3449, 3277, 3121, 2979, 2849,
                               2731,  2621,  2521,  2427,  2341,  2260, 2185, 2114, 2048, 1986};
  int k = g->n < 32 ? rate[g->n] : 65536 / (g->n + 2);
  g->p += ((yes ? 65535 - g->p : -(int)g->p) * (i64)k) / 65536;
  if (g->n < LIMIT) g->n++;
}

/* one decision with n estimates; their weights are learnt, too */
static int decide(State *s, Guess **g, int n, int *weight, int yes) {
  Coder *c = &s->c;
  int d[VIEWS];
  i64 sum = 0;
  for (int i = 0; i < n; i++) d[i] = c->stretch[g[i]->p >> 4], sum += (i64)d[i] * weight[i];
  int p = squash((int)(sum >> 16));
  yes = arithmetic(c, p * 16 + 8, yes);
  int error = ((yes << 12) - p) * 3;
  for (int i = 0; i < n; i++) weight[i] += (d[i] * error + 512) >> 10, learn(g[i], yes);
  return yes;
}

static void putbits(Coder *c, u32 v, int n) {
  c->bits |= (u64)v << c->nbits;
  for (c->nbits += n; c->nbits >= 8; c->nbits -= 8) c->out2[c->at2++] = c->bits & 255, c->bits >>= 8;
}

static u32 getbits(Coder *c, int n) {
  for (; c->nbits < n; c->nbits += 8) {
    c->bits |= (u64)(c->at2 < c->end2 ? c->in2[c->at2] : 0) << c->nbits;
    if (c->at2++ > c->end2) c->bad = 1;
  }
  u32 v = c->bits & ((1u << n) - 1);
  c->bits >>= n;
  c->nbits -= n;
  return v;
}

/* one number x of the given kind at the place j; near1, near2: lengths of numbers near it; size: mean length so far */
static int number(State *s, int kind, int j, int near1, int near2, int size, int x) {
  u32 m = x < 0 ? -x : x;
  int L = 0, node = 1, old = s->length[j];
  while (m >> L) L++;
  for (int i = 4; i >= 0; i--) {
    Guess *g[VIEWS] = {&s->column[j][node], &s->size[kind][size][node], &s->before[j][old][node],
                       &s->near[kind][near1][near2][node], &s->columnsize[j][size][node]};
    node = 2 * node + decide(s, g, VIEWS, s->weight[kind][node], L >> i & 1);
  }
  L = node - 32;
  int l = L < 19 ? L : 19;
  s->length[j] = l;
  if (L == 0) return 0;
  if (L > 24) {
    s->c.bad = 1;
    return 0;
  }
  Guess *g[2] = {&s->sign[j][s->minus[j]], &s->sign0[kind][s->minus[j]]};
  int minus = decide(s, g, 2, s->weight[kind][32], x < 0);
  s->minus[j] = 1 + minus;
  u32 v = 1;
  int left = L - 1;
  if (left) {
    Guess *h[2] = {&s->first[kind][l], &s->first1[j][l]};
    int y = decide(s, h, 2, s->weight[kind][33], m >> --left & 1);
    v = 2 + y;
    if (left) {
      Guess *k[1] = {&s->second[kind][l][y]};
      v = 2 * v + decide(s, k, 1, s->weight[kind][34], m >> --left & 1);
    }
  }
  if (left) {
    if (s->c.dec) v = v << left | getbits(&s->c, left);
    else putbits(&s->c, m & ((1u << left) - 1), left);
  }
  return !s->c.dec ? x : minus ? -(int)v : (int)v;
}

/* the numbers in the modules: number j of n in the certificate r of R, with the byte i at p[(i n + j) R + r] */
static i64 get(const u8 *p, int R, int j, int n, int r, int bytes) {
  i64 v = 0;
  for (int i = 0; i < bytes; i++) v |= (i64)p[(i64)(i * n + j) * R + r] << (8 * i);
  return v;
}

static void put(u8 *p, int R, int j, int n, int r, int bytes, i64 v) {
  for (int i = 0; i < bytes; i++) p[(i64)(i * n + j) * R + r] = v >> (8 * i) & 255;
}

/* 0, -1, 1, -2, 2, ... as 0, 1, 2, 3, 4, ... and back */
static i64 plain(i64 x) { return x < 0 ? -2 * x - 1 : 2 * x; }
static i64 signedvalue(i64 x) { return x & 1 ? -(x / 2 + 1) : x / 2; }

/* R certificates of a triangulation with N vertices, E edges, H faces.
   raw:   the numbers w, n0, n, q, b, k as in the modules (2, 3, 2, 2, 2, 1 bytes; n is never negative)
   box:   for every certificate and every edge the ends of its interval in 1/1024
   model: null, or the coefficients of the prediction, a matrix with N + 3 E rows and columns */
int block(State *s, int N, int E, int H, int R, u8 *raw, const short *box, const short *model) {
  u8 *w = raw, *n0 = w + 2LL * N * R, *n = n0 + 3LL * E * R, *q = n + 2LL * E * R, *b = q + 2LL * E * R,
     *k = b + 2LL * E * R;
  int W = N + 3 * E, dec = s->c.dec, x[COLUMNS], length[COLUMNS];
  if (W + E + H > COLUMNS) return 1;
  for (int r = 0; r < R; r++) {
    if (!dec) {
      for (int i = 0; i < N; i++) x[i] = signedvalue(get(w, R, i, N, r, 2));
      for (int e = 0; e < E; e++) {
        x[N + e] = get(n, R, e, E, r, 2);
        x[N + E + e] = signedvalue(get(q, R, e, E, r, 2));
        x[N + 2 * E + e] = signedvalue(get(b, R, e, E, r, 2));
      }
    }
    int sum = 0;
    for (int j = 0; j < W; j++) { /* w, n, q, b */
      int kind = j < N ? 0 : 1 + (j - N) / E, predicted = model && (kind == 0 || kind == 3), h = 0;
      int size = j ? sum * 2 / j : 0, near1 = j ? length[j - 1] : 0;
      int near2 = kind >= 2 ? length[j - E] : j > 1 ? length[j - 2] : 0;
      size = j ? (size > 22 ? 22 : size) + 1 : 0;
      if (predicted) {
        i64 g = 0;
        for (int i = 0; i < j; i++) g += model[(i64)j * W + i] * x[i];
        h = (int)((g + 2048) >> 12);
        int d = dec || x[j] == 0 ? 0 : x[j] - h + (x[j] >= h); /* 0 stands for the number 0 itself */
        d = number(s, kind, j, near1, near2, size, d);
        x[j] = d == 0 ? 0 : h + d - (d > 0);
      } else x[j] = number(s, kind, j, near1, near2, size, dec ? 0 : x[j]);
      length[j] = s->length[j];
      sum += length[j];
      if (s->c.bad) return 2;
    }
    for (int e = 0; e < E; e++) { /* n0 */
      i64 lo = box[2 * ((i64)r * E + e)], hi = box[2 * ((i64)r * E + e) + 1], a = x[N + e], c = x[N + E + e];
      i64 u = lo * (1024 * a + c * lo), v = hi * (1024 * a + c * hi), usual = -((u < v ? u : v) >> 20);
      int j = W + e;
      int d = number(s, 4, j, e ? length[j - 1] : 0, 0, 0, dec ? 0 : (int)(signedvalue(get(n0, R, e, E, r, 3)) - usual));
      length[j] = s->length[j];
      if (dec) put(n0, R, e, E, r, 3, plain(usual + d));
    }
    int last = 0;
    for (int f = 0; f < H; f++) { /* k */
      int j = W + E + f, y = dec ? 0 : k[(i64)f * R + r], node = 1, old = s->length[j];
      if (y > 15) return 3;
      for (int i = 3; i >= 0; i--) {
        Guess *g[4] = {&s->column[j][node], &s->before[j][old][node], &s->near[5][last][old][node],
                       &s->size[5][last][node]};
        node = 2 * node + decide(s, g, 4, s->weight[5][node], y >> i & 1);
      }
      last = s->length[j] = node - 16;
      if (dec) k[(i64)f * R + r] = last;
    }
    if (dec) {
      for (int i = 0; i < N; i++) put(w, R, i, N, r, 2, plain(x[i]));
      for (int e = 0; e < E; e++) {
        put(n, R, e, E, r, 2, x[N + e]);
        put(q, R, e, E, r, 2, plain(x[N + E + e]));
        put(b, R, e, E, r, 2, plain(x[N + 2 * E + e]));
      }
    }
    if (s->c.bad) return 2;
  }
  return 0;
}

/* end of writing: the lengths of the two streams */
void finish(State *s, i64 *length) {
  Coder *c = &s->c;
  for (int i = 0; i < 4; i++) c->out1[c->at1++] = c->low >> 24, c->low <<= 8;
  if (c->nbits) c->out2[c->at2++] = c->bits & 255;
  length[0] = c->at1;
  length[1] = c->at2;
}
