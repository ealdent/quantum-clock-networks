import Formal.ClockPointerSectors
import Formal.ClockSix

/-!
A normalized stationary solution for every setting field and
completion parameter. Conversely every such solution gives the
same intervention law. There is no prescribed activation order.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Token Circle OrderBell EdgeBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable (i : ZMod n) (v : Directions) (p t r s : Ket Bool)
abbrev Book (n q : ℕ) [NeZero n] [Fact (2 < n)] := Joint (StateSpace n q)
def steady (w : Book n q) := total w = 1 ∧
  operator (protocol i v) (initial p r) (initial t s) w = w

variable (e : (n:ZMod q) ≠ 0)
include e

theorem classification (w : Book n q) :
    steady i v p t r s w ↔
    ∃ u, weight u = 1 ∧ Wall.energy (fixed (graph n)) u = 0 ∧
      w = memory (protocol i v) p t r s u := by
  rw [steady,stationary _ _ _ _ e]
  exact Notebook.ground ..

def reference (n q : ℕ) [NeZero n] [Fact (2 < n)] [NeZero q] : Wave n q :=
  Wall.ground (fixed (graph n)) q

theorem canonical :
    weight (reference n q) = 1 ∧ Wall.energy (fixed (graph n)) (reference n q) = 0 := by
  have d := Six.prepared (fixed (graph n)) e (inferInstance : Fintype (StateSpace n q))
  exact ⟨d.1,d.2.1⟩

theorem exists_state : ∃ w : Book n q, steady i v p t r s w :=
  ⟨_,(classification i v p t r s e _).mpr ⟨reference n q,(canonical e).1,(canonical e).2,rfl⟩⟩

variable {i v p t r s} {w : Book n q} (k : steady i v p t r s w)
include k
theorem probabilities (a b : Bool) (x y : Reply) :
    seen a b x y w = prob p a * prob t b *
      law (protocol i v) r s (reference n q) a b x y := by
  obtain ⟨u,m,g,rfl⟩ := (classification _ _ _ _ _ _ e w).mp k
  rw [response,sectors u e g m v i (reference n q) (canonical e).2 (canonical e).1]

theorem weights (a b : Bool) : settings w a b = prob p a * prob t b := by
  obtain ⟨u,m,_,rfl⟩ := (classification _ _ _ _ _ _ e w).mp k
  exact Notebook.independent _ _ _ _ _ _ _ _ m

theorem intervention (a b : Bool) (x y : Reply) (h : prob p a ≠ 0) (l : prob t b ≠ 0)
    {z : Book n q} (d : steady i v (clamp a) (clamp b) r s z) :
    seen a b x y w / settings w a b = seen a b x y z := by
  rw [probabilities e k,weights e k,probabilities e d,clamped,clamped]
  field_simp

theorem score (h : free p) (l : free t) :
    statistic w = prob r true * prob s true * predicted n v 1 := by
  obtain ⟨u,m,g,rfl⟩ := (classification _ _ _ _ _ _ e w).mp k
  rw [all_trials _ _ _ _ _ _ m h l,EdgeBell.exact_score _ i u e g m]

end ClockNetwork.Notebook
