// Differential test driver for kitten (kitten.c in embedded mode).
//
// Reads a script of kitten API calls (one per line, see gen.py) and prints
// the results.  The Lean driver test/KittenDriver.lean reads the same script
// and must print the same output.  Status preconditions of the API are
// checked here (the call is skipped with "skip") so that invalid usage never
// aborts.  Link against a release build of Kissat (libkissat.a).

#include "internal.h"
#include "kitten.h"
#include "random.h"

#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned ids[1 << 20];
static unsigned nids;

static void traverse_id (void *state, unsigned id) {
  (void) state;
  if (nids < sizeof ids / sizeof *ids)
    ids[nids++] = id;
}

static unsigned nclauses;

static void traverse_clause (void *state, bool learned, size_t size,
                             const unsigned *lits) {
  (void) state;
  nclauses++;
  printf ("c %d", (int) learned);
  for (size_t i = 0; i < size; i++)
    printf (" %u", lits[i]);
  fputc ('\n', stdout);
}

static char line[1 << 22];
static unsigned lits[1 << 20];

static unsigned long long next_number (char **p) {
  return strtoull (*p, p, 10);
}

int main (int argc, char **argv) {
  FILE *file = argc > 1 ? fopen (argv[1], "r") : stdin;
  if (!file) {
    fprintf (stderr, "driver: can not open script\n");
    return 1;
  }
  struct kissat *solver = 0;
  kitten *kitten = 0;
  // Driver state for the preconditions that kitten does not expose.
  bool antecedents = false, assumed = false, bad_empty = false;
  unsigned clauses = 0;
  while (fgets (line, sizeof line, file)) {
    char *p = line;
    while (*p == ' ')
      p++;
    char *cmd = p;
    while (*p && *p != ' ' && *p != '\n')
      p++;
    if (*p)
      *p++ = 0;
    if (!*cmd)
      continue;
    if (!strcmp (cmd, "new")) {
      if (kitten)
        kitten_release (kitten);
      if (solver)
        kissat_release (solver);
      solver = kissat_init ();
      kitten = kitten_embedded (solver);
      antecedents = assumed = bad_empty = false;
      clauses = 0;
      puts ("new");
    } else if (!strcmp (cmd, "pick")) {
      generator rng = next_number (&p);
      unsigned l = next_number (&p);
      unsigned r = next_number (&p);
      unsigned res = kissat_pick_random (&rng, l, r);
      printf ("pick %u %" PRIu64 "\n", res, rng);
    } else if (!strcmp (cmd, "clear")) {
      kitten_clear (kitten);
      antecedents = assumed = bad_empty = false;
      clauses = 0;
    } else if (!strcmp (cmd, "track")) {
      kitten_track_antecedents (kitten);
      antecedents = true;
    } else if (!strcmp (cmd, "clause")) {
      unsigned id = next_number (&p);
      unsigned except = next_number (&p);
      unsigned n = next_number (&p), size = 0;
      for (unsigned i = 0; i < n; i++) {
        lits[i] = next_number (&p);
        if (lits[i] != except)
          size++;
      }
      if (!size && clauses)
        bad_empty = true;
      clauses++;
      kitten_clause_with_id_and_exception (kitten, id, n, lits, except);
    } else if (!strcmp (cmd, "assume")) {
      unsigned lit = next_number (&p);
      kitten_assume (kitten, lit);
      assumed = true;
    } else if (!strcmp (cmd, "limit")) {
      uint64_t delta = next_number (&p);
      kitten_set_ticks_limit (kitten, delta);
    } else if (!strcmp (cmd, "nolimit")) {
      kitten_no_ticks_limit (kitten);
    } else if (!strcmp (cmd, "terminate")) {
      solver->termination.flagged = next_number (&p) != 0;
    } else if (!strcmp (cmd, "solve")) {
      int res = kitten_solve (kitten);
      printf ("solve %d %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", res,
              solver->statistics.kitten_ticks,
              solver->statistics.kitten_propagations,
              solver->statistics.kitten_solved);
    } else if (!strcmp (cmd, "core")) {
      if (kitten_status (kitten) != 20 || !antecedents)
        puts ("skip");
      else {
        uint64_t learned = 0;
        unsigned original = kitten_compute_clausal_core (kitten, &learned);
        printf ("core %u %" PRIu64 "\n", original, learned);
      }
    } else if (!strcmp (cmd, "coreids")) {
      if (kitten_status (kitten) != 21)
        puts ("skip");
      else {
        nids = 0;
        kitten_traverse_core_ids (kitten, 0, traverse_id);
        printf ("ids %u", nids);
        for (unsigned i = 0; i < nids; i++)
          printf (" %u", ids[i]);
        fputc ('\n', stdout);
      }
    } else if (!strcmp (cmd, "coreclauses")) {
      if (kitten_status (kitten) != 21)
        puts ("skip");
      else {
        nclauses = 0;
        kitten_traverse_core_clauses (kitten, 0, traverse_clause);
        printf ("clauses %u\n", nclauses);
      }
    } else if (!strcmp (cmd, "shrink")) {
      if (kitten_status (kitten) != 21 || assumed || bad_empty)
        puts ("skip");
      else {
        kitten_shrink_to_clausal_core (kitten);
        puts ("shrink");
      }
    } else if (!strcmp (cmd, "shuffle")) {
      if (kitten_status (kitten))
        puts ("skip");
      else {
        kitten_shuffle_clauses (kitten);
        puts ("shuffle");
      }
    } else if (!strcmp (cmd, "randomize")) {
      kitten_randomize_phases (kitten);
    } else if (!strcmp (cmd, "flipphases")) {
      kitten_flip_phases (kitten);
    } else if (!strcmp (cmd, "value")) {
      unsigned lit = next_number (&p);
      if (kitten_status (kitten) != 10)
        puts ("skip");
      else
        printf ("value %u %d\n", lit, (int) kitten_value (kitten, lit));
    } else if (!strcmp (cmd, "model")) {
      unsigned vars = next_number (&p);
      if (kitten_status (kitten) != 10)
        puts ("skip");
      else {
        fputs ("model", stdout);
        for (unsigned idx = 0; idx < vars; idx++)
          printf (" %d", (int) kitten_value (kitten, 2 * idx));
        fputc ('\n', stdout);
      }
    } else if (!strcmp (cmd, "fixed")) {
      unsigned lit = next_number (&p);
      printf ("fixed %u %d\n", lit, (int) kitten_fixed (kitten, lit));
    } else if (!strcmp (cmd, "flip")) {
      unsigned lit = next_number (&p);
      if (kitten_status (kitten) != 10)
        puts ("skip");
      else
        printf ("flip %u %d\n", lit, (int) kitten_flip_literal (kitten, lit));
    } else if (!strcmp (cmd, "failed")) {
      unsigned lit = next_number (&p);
      if (kitten_status (kitten) != 20)
        puts ("skip");
      else
        printf ("failed %u %d\n", lit, (int) kitten_failed (kitten, lit));
    } else if (!strcmp (cmd, "status")) {
      printf ("status %d\n", kitten_status (kitten));
    } else if (!strcmp (cmd, "ticks")) {
      printf ("ticks %" PRIu64 "\n", solver->statistics.kitten_ticks);
    } else {
      fprintf (stderr, "driver: unknown command '%s'\n", cmd);
      return 1;
    }
  }
  if (kitten)
    kitten_release (kitten);
  if (solver)
    kissat_release (solver);
  return 0;
}
