// Stirred runs in wide boxes, for the section on an inverse cascade in docs/quantum-fluid.md. The steps are those of js/fluid.js, in C with FFTW
// and in single precision, since a run in the widest box takes 12 minutes even so. wide_boxes.mjs reads what this writes.
//
//     gcc -O3 -march=native -ffast-math tests/reference/wide_boxes.c -o wide_boxes -lfftw3f -lm
//     ./wide_boxes n=512 box=459 paddles=8 warm=0.002 seed=1 run.bin
//
// Lengths in ξ, times in ξ/c, energies in μ. For each look it writes the time, ψ and the potential of the loop.

#include <complex.h>
#include <fftw3.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef fftwf_complex Point;

static int count;
static char **given;
static double option(const char *name, double usual) {
  size_t length = strlen(name);
  for (int i = 1; i < count; i++)
    if (!strncmp(given[i], name, length) && given[i][length] == '=') return atof(given[i] + length + 1);
  return usual;
}
static float density(Point z) { return crealf(z) * crealf(z) + cimagf(z) * cimagf(z); }

/* As in js/fluid.js: with longer steps the shortest wave meets itself again at every step and grows. */
static double longest_step(double dx) {
  double low = 0, high = dx * dx / M_PI;
  for (int i = 0; i < 60; i++) {
    const double mid = (low + high) / 2;
    if (M_PI * M_PI * mid / (dx * dx) + 2 * atan(mid) < M_PI) low = mid;
    else high = mid;
  }
  return low;
}

int main(int argc, char **argv) {
  if (argc < 2 || strchr(argv[argc - 1], '=')) return fprintf(stderr, "the last word is the file to write\n"), 1;
  count = argc - 1;
  given = argv;
  const int n = option("n", 512), side = option("paddles", 8), paddles = side * side;
  const double box = option("box", 459), dx = option("dx", 1), dt = option("dt", fmin(0.25 * dx * dx, 0.95 * longest_step(dx))), until = option("until", 3000), from = option("from", 1500), look = option("look", 100);
  const double speed = option("speed", 0.5), waist = option("waist", 4.9), height = option("height", 4), radius = option("radius", 0.24) * box / side;
  const double rate = option("rate", 0.0176), cut = option("cut", 1.14), warm = option("warm", 0), off = option("off", 1e30);
  const double longest = 2 * M_PI / option("longest", 512); // waves longer than this get no deeper potential than it, or in the widest box the loop's limit is all it does
  const int every = lround(0.5 / dt); // the loop looks every 0.5 ξ/c or so
  if (!(dt > 0 && dt <= longest_step(dx))) return fprintf(stderr, "a step in time must be above 0 and at most %g with points %g apart, got %g\n", longest_step(dx), dx, dt), 1;
  srand48((long)option("seed", 1));

  const size_t size = (size_t)n * n;
  Point *psi = fftwf_malloc(size * sizeof(Point)), *z = fftwf_malloc(size * sizeof(Point));
  float *walls = malloc(4 * size), *V = malloc(4 * size), *control = calloc(size, 4), *last = malloc(4 * size), *gain = malloc(4 * size);
  float *turn_c = malloc(4 * size), *turn_s = malloc(4 * size), *x = malloc(4 * n);
  fftwf_plan there = fftwf_plan_dft_2d(n, n, psi, psi, FFTW_FORWARD, FFTW_MEASURE), back = fftwf_plan_dft_2d(n, n, psi, psi, FFTW_BACKWARD, FFTW_MEASURE);
  fftwf_plan z_there = fftwf_plan_dft_2d(n, n, z, z, FFTW_FORWARD, FFTW_MEASURE), z_back = fftwf_plan_dft_2d(n, n, z, z, FFTW_BACKWARD, FFTW_MEASURE);

  const double dk = 2 * M_PI / n / dx, time = every * dt;
  for (int i = 0; i < n; i++) x[i] = (i + 0.5 - n / 2.0) * dx;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) {
      const size_t q = (size_t)i * n + j;
      const double kx = (i < n / 2 ? i : i - n) * dk, ky = (j < n / 2 ? j : j - n) * dk, k2 = kx * kx + ky * ky, k = sqrt(k2);
      const double w = k * sqrt(1 + k2 / 4), a = w * time;
      const double most = a > 0 && a < M_PI / 2 ? cos(a) * w * w * time / (4 * pow(sin(a / 2), 2)) / 2 : 0; // half of what feeds a wave
      gain[q] = k2 > 0 ? 2 * fmin(rate * fmin(1, k2 / longest / longest) * exp(-pow(k / cut, 6)), most) / k2 / size / time : 0;
      const double fade = exp(-warm * k2 * dt / 2) / size;
      turn_c[q] = cos(k2 * dt / 2) * fade;
      turn_s[q] = -sin(k2 * dt / 2) * fade;
      const double out = fmax(fabs(x[i]), fabs(x[j])) - box / 2;
      walls[q] = out < -20 ? 0 : 2.5 * (1 + tanh(out));
      psi[q] = sqrt(fmax(1 - walls[q], 0));
    }

  // To rest between the walls, in imaginary time.
  for (int s = 0; s < 60; s++) {
    for (size_t q = 0; q < size; q++) psi[q] *= expf(-0.2f * (walls[q] + density(psi[q]) - 1));
    fftwf_execute(there);
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++) {
        const double kx = (i < n / 2 ? i : i - n) * dk, ky = (j < n / 2 ? j : j - n) * dk;
        psi[(size_t)i * n + j] *= exp(-0.1 * (kx * kx + ky * ky)) / size;
      }
    fftwf_execute(back);
  }
  for (size_t q = 0; q < size; q++) last[q] = density(psi[q]);

  double *phase = malloc(paddles * sizeof(double));
  for (int a = 0; a < paddles; a++) phase[a] = 2 * M_PI * drand48();
  FILE *out = fopen(argv[argc - 1], "wb");
  if (!out) return perror(argv[argc - 1]), 1;
  double t = 0;

  // Walls, loop and paddles, as they push at the time t. Neighbouring paddles turn opposite ways.
#define BUILD()                                                                                                                                  \
  do {                                                                                                                                           \
    for (size_t q = 0; q < size; q++) V[q] = walls[q] + control[q];                                                                              \
    for (int a = 0; a < paddles && t < off; a++) {                                                                                               \
      const int i = a % side, j = a / side;                                                                                                      \
      const double angle = phase[a] + ((i + j) % 2 ? 1 : -1) * speed * t / radius, reach = 2.4 * waist;                                          \
      const double X = ((i + 0.5) / side - 0.5) * box + radius * cos(angle), Y = ((j + 0.5) / side - 0.5) * box + radius * sin(angle);           \
      for (int u = fmax(ceil((X - reach - x[0]) / dx), 0); u <= fmin(floor((X + reach - x[0]) / dx), n - 1); u++)                                              \
        for (int v = fmax(ceil((Y - reach - x[0]) / dx), 0); v <= fmin(floor((Y + reach - x[0]) / dx), n - 1); v++)                                            \
          V[(size_t)u * n + v] += fmin(t / 30, 1) * height * exp(-2 * ((x[u] - X) * (x[u] - X) + (x[v] - Y) * (x[v] - Y)) / waist / waist);      \
    }                                                                                                                                            \
  } while (0)
#define KICK()                                                                                                                                   \
  for (size_t q = 0; q < size; q++) {                                                                                                            \
    const float a = crealf(psi[q]), b = cimagf(psi[q]), e = (V[q] + a * a + b * b - 1) * dt / 2, fade = expf(-warm * e);                         \
    const float c = cosf(e) * fade, s = -sinf(e) * fade;                                                                                         \
    psi[q] = (a * c - b * s) + I * (a * s + b * c);                                                                                              \
  }

  const long steps = lround(until / dt), each = lround(look / dt);
  BUILD();
  for (long step = 0;; step++) {
    if (step % each == 0 && t >= from) {
      const float head[2] = {t, 0};
      fwrite(head, 4, 2, out);
      fwrite(psi, sizeof(Point), size, out);
      fwrite(control, 4, size, out);
    }
    if (step == steps) break;
    KICK();
    fftwf_execute(there);
    for (size_t q = 0; q < size; q++) {
      const float a = crealf(psi[q]), b = cimagf(psi[q]);
      psi[q] = (a * turn_c[q] - b * turn_s[q]) + I * (a * turn_s[q] + b * turn_c[q]);
    }
    fftwf_execute(back);
    t += dt;
    if (rate > 0 && (step + 1) % every == 0) {
      for (size_t q = 0; q < size; q++) {
        const float d = density(psi[q]);
        z[q] = d - last[q];
        last[q] = d;
      }
      fftwf_execute(z_there);
      for (size_t q = 0; q < size; q++) z[q] *= gain[q];
      fftwf_execute(z_back);
      for (size_t q = 0; q < size; q++) control[q] = fmaxf(fminf(crealf(z[q]), 0.5f), -0.5f);
    }
    BUILD();
    KICK();
  }
  return fclose(out);
}
