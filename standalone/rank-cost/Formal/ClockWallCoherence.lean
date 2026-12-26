import Formal.ClockWallEmbedding

/-!
Any finite isometric readout of the settings and rows has the same
reference law for all ground states. The error bound for an approximate
preparation is independent of the colors and their degeneracy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))

omit [NeZero q] [Fintype B] in
theorem scaled (a : ℂ) (d : Index n q → ℂ) :
    history F h (fun r => a * d r) =
    fun p z => (a / level (fixed (graph n))) * embed d (Program.ground F h) p z := by
  let b := level (fixed (graph n))
  have nz : b ≠ 0 := by
    have t := count_pos (fixed (graph n))
    have s : 0 < Complex.normSq b := by unfold b; rw [level_sq]; positivity
    exact fun k => by rw [k,map_zero] at s; exact (lt_irrefl _ s)
  funext p z
  change _ = (a / b) * embed d (family F h b) p z
  simp only [history,embed,assemble,profile,lift,family,Token.flat]
  split_ifs <;> field_simp <;> ring

variable (e : (n:ZMod q) ≠ 0) (u : Wave n q B)
variable {Y : Type} [Fintype Y] (M : ZMod n → Probe (Visible n B) Y)
    (K : Paint n q → Probe (Visible n B) Y)
include e

theorem coherent (unit : mass u = 1) (same : ∀ t c, K (texture t c) = M t) :
    (observe M (Program.ground F h) - observedBy K u)^2 ≤ amplification n * joint F h u := by
  obtain ⟨d,s,a,k⟩ := aligned_fit F h e u
  have mv : mass (embed d (Program.ground F h)) = 1 :=
    (embed_mass e d _ s).trans (Program.normalized F h (track n)).1
  rw [scaled] at k
  rw [← embed_observable e d _ s M K same]
  exact (test_bound K _ _ unit mv _).trans k

theorem indistinguishable (unit : mass u = 1) (z : joint F h u = 0) (same : ∀ t c, K (texture t c) = M t) :
    observedBy K u = observe M (Program.ground F h) := by
  have k := coherent F h e u M K unit same
  rw [z,mul_zero] at k
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _)))).symm

end ClockNetwork.Wall
