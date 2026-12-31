import TorusQuadraticCoreOps

/-! # Cutoff traveling-wave ladders and their first commutators -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a : ℝ} {x : Space} {n N : ℕ} {A : Finset Site} {i : Site}

/-- Adjoint of the one-particle creation with cutoff on the incoming sector. -/
def annihilation (i : AllMode) (N : ℕ) : Space →L[ℂ] Space := (creation i N 0).adjoint

theorem annihilation_norm (i : AllMode) (N : ℕ) :
    ‖annihilation i N‖ ≤ Real.sqrt ((N:ℝ) + 1) := by
  rw [annihilation,adjoint.norm_map]
  exact creation_norm _ _ _

theorem annihilation_adjoint (i : AllMode) (N : ℕ) :
    (annihilation i N).adjoint = creation i N 0 :=
  ContinuousLinearMap.adjoint_adjoint _

theorem annihilation_cap (i : AllMode) (N : ℕ) (hx : ParticleCap x n) :
    ParticleCap (annihilation i N x) n := by
  intro μ hμ
  have he : x (i ::ₘ μ) ≠ 0 := by
    intro h
    exact hμ (by simp [annihilation,creation_adjoint,h])
  exact (Nat.le_succ _).trans (by simpa only [Multiset.card_cons] using hx _ he)

namespace CCR

theorem adjoint_mul (R T : Space →L[ℂ] Space) :
    (R*T).adjoint = T.adjoint * R.adjoint :=
  ContinuousLinearMap.adjoint_comp R T

theorem annihilation_swap (i j : AllMode) (N : ℕ) (x : Space) :
    annihilation i N (annihilation j N x) = annihilation j N (annihilation i N x) := by
  by_cases h : i = j
  · rw [h]
  apply lp.ext
  funext μ
  simp only [annihilation,creation_adjoint,Nat.add_zero,Multiset.card_cons,
    Multiset.count_cons_of_ne h,Multiset.count_cons_of_ne (Ne.symm h)]
  rw [Multiset.cons_swap i j μ]
  split <;> [split <;> ring; rfl]

theorem creation_swap (i j : AllMode) (N : ℕ) (x : Space) :
    creation i N 0 (creation j N 0 x) = creation j N 0 (creation i N 0 x) := by
  have he : creation i N 0 * creation j N 0 = creation j N 0 * creation i N 0 := by
    apply adjoint.injective
    rw [adjoint_mul,adjoint_mul]
    exact ContinuousLinearMap.ext fun y => annihilation_swap j i N y
  exact congrArg (fun T : Space →L[ℂ] Space => T x) he

private theorem down_up (i : AllMode) (N : ℕ) (x : Space) (μ : AllOcc) :
    creation i N 0 (annihilation i N x) μ =
      if μ.card ≤ N+1 then (μ.count i : ℂ) * x μ else 0 := by
  by_cases hi : i ∈ μ
  · obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem hi
    simp only [creation_cons,Multiset.card_cons,Multiset.count_cons_self,Nat.add_zero,
      Nat.add_le_add_iff_right]
    split
    next h =>
      rw [raised,annihilation,creation_adjoint,Nat.add_zero,if_pos h,← mul_assoc,
        ← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    rfl
  simp [creation_absent _ _ _ _ hi,Multiset.count_eq_zero_of_notMem hi]

theorem annihilation_creation (i j : AllMode) (hx : ParticleCap x n) (hn : n ≤ N) :
    annihilation i N (creation j N 0 x) =
      creation j N 0 (annihilation i N x) + if i = j then x else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    apply lp.ext
    funext μ
    change countPlus i N x μ = creation i N 0 (annihilation i N x) μ + x μ
    rw [countPlus_apply,down_up]
    by_cases hu : x μ = 0
    · simp [hu]
    have hμ := (hx μ hu).trans hn
    rw [if_pos hμ,if_pos (hμ.trans (Nat.le_succ _))]
    ring
  rw [if_neg h,add_zero]
  apply lp.ext
  funext μ
  by_cases hj : j ∈ μ
  · obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem hj
    rw [annihilation,creation_adjoint,Multiset.cons_swap i j ν]
    simp only [creation_cons,raised,creation_adjoint,Nat.add_zero,Multiset.card_cons,
      Multiset.count_cons_of_ne h,Multiset.count_cons_of_ne (Ne.symm h)]
    by_cases hv : ν.card + 1 ≤ N
    · rw [if_pos hv,if_pos hv,if_pos (by omega),if_pos (by omega)]
      ring
    have hz : x (i ::ₘ ν) = 0 := by
      by_contra hh
      exact hv (by simpa only [Multiset.card_cons] using (hx _ hh).trans hn)
    simp [hv,hz]
  have hj' : j ∉ i ::ₘ μ := by simp [Ne.symm h,hj]
  simp [annihilation,creation_adjoint,creation_absent _ _ _ _ hj',
    creation_absent _ _ _ _ hj]

#print axioms annihilation_cap
#print axioms annihilation_swap
#print axioms creation_swap
#print axioms annihilation_creation
end CCR

end ADM.Quantum.Osgood.Quadratic
