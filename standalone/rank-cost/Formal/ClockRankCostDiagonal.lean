import Formal.ClockRankCostBasis

/-!
Assign one real scalar to an entire energy eigenspace.
The diagonal operator is Hermitian and has no other eigenvalues.
Repeated scalars on different spaces are allowed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage Selection
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
variable {H P : Operator X} {E : I → ℝ} (B : Bands H E) (s : SymmetricOp H)

def diagonal (f : ℝ → ℝ) : Operator X := ∑ i, (f (E i):ℂ) • B.part i

omit [DecidableEq I] in
theorem herm (f : ℝ → ℝ) : SymmetricOp (diagonal B f) := by
  intro u v
  simp only [diagonal,LinearMap.sum_apply,LinearMap.smul_apply,dot_sum_left,dot_sum_r,
    dot_scale_l,dot_scale_r,Complex.conj_ofReal]
  exact sum_congr rfl fun i _ => congrArg (_ * ·) (B.herm i u v)

include s
theorem at_band (f : ℝ → ℝ) (i : I) (v : X → ℂ) :
    diagonal B f (B.part i v) = (f (E i):ℂ) • B.part i v := by
  simp only [diagonal,LinearMap.sum_apply,LinearMap.smul_apply,B.split s]
  simp [smul_ite]

theorem on_part (f : ℝ → ℝ) (i : I) (v : X → ℂ) :
    B.part i (diagonal B f v) = (f (E i):ℂ) • B.part i v := by
  simp only [diagonal,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,B.split s]
  simp [smul_ite]

theorem spectrum (f : ℝ → ℝ) (t : ℝ) (e : Spectrum.Level (diagonal B f) t) :
    ∃ i : Set.range (f ∘ E), t = i.val := by
  obtain ⟨v,p,m⟩ := e
  by_contra h
  apply p
  rw [← B.total v]
  apply sum_eq_zero
  intro i _
  have d : (f (E i):ℂ) ≠ t := by
    exact_mod_cast (show f (E i) ≠ t from fun q => h ⟨Set.rangeFactorization (f ∘ E) i,q.symm⟩)
  have a := on_part B s f i v
  rw [m,map_smul] at a
  exact (smul_eq_zero.mp (show ((f (E i):ℂ)-t) • B.part i v = 0 by
    rw [sub_smul,a,sub_self])).resolve_left (sub_ne_zero.mpr d)

end ClockNetwork.RankCost
