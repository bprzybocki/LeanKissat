import LeanKissat.Proofs.FactorInv
import LeanKissat.Search.Sweep

/-!
# Stale large watches during sweeping

During sweeping the watch lists may hold stale large watches: C keeps the watch of a shrunken
clause in the list of the substituted literal, and the false literals removed from a clause keep
their watches. A stale watch is in the list of a false literal or of a literal that is no longer a
representative, so the clauses watched by an unassigned representative contain it.
-/

namespace LeanKissat
namespace Solver

/-- The non-garbage large clauses watched by `l` contain `l`, unless `l` is false or `N l` (`l` is
  not a representative). -/
def Stale (t : Solver) (N : Lit → Prop) : Prop :=
  ∀ (l : Lit), l.toNat < 2 * t.vars.toNat → ∀ w ∈ (t.watchesOf l).data.toList, watchIsBinary w = false →
    t.arena.garbage (watchRef w) = false → l ∈ t.clauseL (watchRef w) ∨ t.IsFalse l ∨ N l

theorem Stale.mono {t : Solver} {N N' : Lit → Prop} (h : Stale t N) (hN : ∀ l, N l → N' l) : Stale t N' :=
  fun l hl w hw hb hg => (h l hl w hw hb hg).imp_right (Or.imp_right (hN l))

/-- The live large clauses watched by `l` are watched once by `l`, unless `l` is false or `N l`
  (connecting a clause adds one watch per literal, and C relies on it). -/
def Uniq (t : Solver) (N : Lit → Prop) : Prop :=
  ∀ (l : Lit), l.toNat < 2 * t.vars.toNat → ¬ t.IsFalse l → ¬ N l →
    ((t.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !t.arena.garbage (watchRef w))).Nodup

theorem Uniq.mono {t : Solver} {N N' : Lit → Prop} (h : Uniq t N) (hN : ∀ l, N l → N' l) : Uniq t N' :=
  fun l hl hf hn => h l hl hf (fun e => hn (hN l e))

end Solver
end LeanKissat
