import Hubble

/- A universe with the parts that are observed: a positive cosmological constant, matter, radiation, and curved space that is not the same in all directions nor at all places. All is written out. -/
namespace Observed
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble
open scoped Topology InnerProductSpace

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The factors of the squares of the momenta, with `8πG = 1`: of the logarithm of the size, of the two distortions, of a field, and of a field that makes radiation. -/
noncomputable def share : Fin 5 → ℝ := ![1 / 12, -1 / 12, -1 / 12, -1 / 2, -1 / 2]

/-- They go as one over the volume, but for radiation as one over the size. -/
def power : Fin 5 → ℝ := ![-3, -3, -3, -3, -1]

noncomputable def factor (i j : X × Fin 5) (y : X × Fin 5 → ℝ) : ℝ := if i = j then share i.2 * Real.exp (power i.2 * y (i.1, 0)) else 0

/-- The curvature of space at every place, which may be any smooth function `V` of the distortions, and the slopes of the size and of the field between linked places. -/
noncomputable def bent (V : X → (Fin 2 → ℝ) → ℝ) (w : X → X → ℝ) (y : X × Fin 5 → ℝ) : ℝ :=
  ∑ x, Real.exp (y (x, 0)) * V x ![y (x, 1), y (x, 2)] + ∑ x, ∑ z, w x z * (Real.exp ((y (x, 0) + y (z, 0)) / 2) * ((y (x, 3) - y (z, 3)) ^ 2 / 2 - (y (x, 0) - y (z, 0)) ^ 2))

/-- Matter at rest. Its mass at every place may depend on the field. -/
noncomputable def dust (M : X → ℝ → ℝ) (y : X × Fin 5 → ℝ) : ℝ := ∑ x, M x (y (x, 3))

/-- Radiation, and the energy of the field that makes it. -/
noncomputable def light (R : X → ℝ → ℝ) (y : X × Fin 5 → ℝ) : ℝ := ∑ x, Real.exp (-y (x, 0)) * R x (y (x, 4))

def sizes (X : Type*) [Fintype X] [DecidableEq X] : Finset (X × Fin 5) := Finset.univ.filter fun i => i.2 = 0

def rays (X : Type*) [Fintype X] [DecidableEq X] : Finset (X × Fin 5) := Finset.univ.filter fun i => i.2 = 4

theorem up_size (y : X × Fin 5 → ℝ) (s : ℝ) (x : X) : (y + s • up (sizes X)) (x, 0) = y (x, 0) + s := by simp [up, sizes]

theorem up_else (y : X × Fin 5 → ℝ) (s : ℝ) (x : X) {i : Fin 5} (h : i ≠ 0) : (y + s • up (sizes X)) (x, i) = y (x, i) := by simp [up, sizes, h]

/-- **This is a universe** as in `Hubble`. -/
theorem whole [Nonempty X] {Λ : ℝ} (lam : 0 < Λ) {V : X → (Fin 2 → ℝ) → ℝ} (sV : ∀ x, ContDiff ℝ 2 (V x)) (w : X → X → ℝ) {M : X → ℝ → ℝ} (sM : ∀ x, ContDiff ℝ 2 (M x)) {R : X → ℝ → ℝ} (cR : ∀ x, Continuous (R x)) :
    Universe (sizes X) (rays X) (1 / 12) Λ factor (bent V w) (dust M) (light R) where
  some := ⟨(Classical.arbitrary X, 0), by simp [sizes]⟩
  apart i h := by simp only [rays, sizes, Finset.mem_filter, Finset.mem_univ, true_and] at *; rw [h]; decide
  pos := by norm_num
  lam := lam
  even i j y := by
    unfold factor
    by_cases h : i = j
    · rw [h]
    · rw [if_neg h, if_neg fun e => h e.symm]
  factor i j := by
    unfold factor; split_ifs
    · exact contDiff_const.mul (contDiff_const.mul (contDiff_apply ℝ ℝ _)).exp
    · exact contDiff_const
  curve := by
    refine (ContDiff.sum fun x _ => (contDiff_apply ℝ ℝ _).exp.mul ((sV x).comp (contDiff_pi.mpr fun i => ?_))).add (ContDiff.sum fun x _ => ContDiff.sum fun z _ => contDiff_const.mul (((((contDiff_apply ℝ ℝ _).add (contDiff_apply ℝ ℝ _)).div_const _).exp).mul ((((contDiff_apply ℝ ℝ _).sub (contDiff_apply ℝ ℝ _)).pow 2).div_const _ |>.sub (((contDiff_apply ℝ ℝ _).sub (contDiff_apply ℝ ℝ _)).pow 2))))
    fin_cases i
    · exact contDiff_apply ℝ ℝ _
    · exact contDiff_apply ℝ ℝ _
  rest := ContDiff.sum fun x _ => (sM x).comp (contDiff_apply ℝ ℝ _)
  cont := continuous_finset_sum _ fun x _ => (Real.continuous_exp.comp (continuous_apply _).neg).mul ((cR x).comp (continuous_apply _))
  size a h j y := by
    simp only [sizes, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨x, i⟩ := a
    simp only at h; subst h
    unfold factor; rfl
  heavy i j _ _ h y s := by
    unfold factor
    split_ifs with e
    · subst e
      obtain ⟨x, i⟩ := i
      have : power i = -3 := by
        simp only [rays, Finset.mem_filter, Finset.mem_univ, true_and, and_self] at h
        fin_cases i <;> first | rfl | exact absurd rfl h
      simp only [up_size, this]
      rw [mul_add, Real.exp_add]; ring
    · rw [mul_zero]
  light i hi j hj y s := by
    unfold factor
    split_ifs with e
    · obtain ⟨x, i⟩ := i
      have : power i = -1 := by simp only [rays, Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hi]; rfl
      simp only [up_size, this]
      rw [mul_add, Real.exp_add]; ring
    · rw [mul_zero]
  curves y s := by
    unfold bent
    simp only [up_size, up_else y s _ (show (1 : Fin 5) ≠ 0 by decide), up_else y s _ (show (2 : Fin 5) ≠ 0 by decide), up_else y s _ (show (3 : Fin 5) ≠ 0 by decide)]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Real.exp_add, one_mul]; ring
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [show (y (x, 0) + s + (y (z, 0) + s)) / 2 = (y (x, 0) + y (z, 0)) / 2 + 1 * s by ring, Real.exp_add]; ring
  rests y s := by
    unfold dust
    simp only [up_else y s _ (show (3 : Fin 5) ≠ 0 by decide)]; simp
  alone₁ i hi y := by
    simp only [rays, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨x, i⟩ := i
    simp only at hi; subst hi
    have : ∀ s : ℝ, bent V w (y + s • dir (x, 4)) = bent V w y := fun s => by simp [bent, dir_at]
    unfold rise; simp only [this]; exact deriv_const _ _
  alone₀ i hi y := by
    simp only [rays, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨x, i⟩ := i
    simp only at hi; subst hi
    have : ∀ s : ℝ, dust M (y + s • dir (x, 4)) = dust M y := fun s => by simp [dust, dir_at]
    unfold rise; simp only [this]; exact deriv_const _ _
  thins := by
    have c : Continuous (light R) := continuous_finset_sum _ fun x _ => (Real.continuous_exp.comp (continuous_apply _).neg).mul ((cR x).comp (continuous_apply _))
    refine (Scales.grows (m := -1) (fun y s => ?_) c).dies (by norm_num)
    unfold light
    simp only [up_size, up_else y s _ (show (4 : Fin 5) ≠ 0 by decide)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [neg_add, Real.exp_add, neg_one_mul]; ring

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {j : State (volume : Measure (X × Fin 5 → ℝ)) →ₗᵢ[ℂ] J}

/-- **Time in a universe with everything that is observed**, in the time of clocks that are carried along. `Λ` is positive. Space may be curved in any way at every place, matter may be spread in any way, there is radiation, and linked places act on each other through the slopes of the size and the field. -/
theorem emerges [Nonempty X] (dense : DenseRange j) {Λ : ℝ} (lam : 0 < Λ) {V : X → (Fin 2 → ℝ) → ℝ} (sV : ∀ x, ContDiff ℝ 2 (V x)) (w : X → X → ℝ) {M : X → ℝ → ℝ} (sM : ∀ x, ContDiff ℝ 2 (M x)) {R : X → ℝ → ℝ} (cR : ∀ x, Continuous (R x)) :
    Emerges j (flux factor (energy (sizes X) Λ (bent V w) (dust M) (light R))) := Hubble.emerges dense (whole lam sV w sM cR)

/-- The size grows at the rate that Einstein's equations give for an empty universe with `Λ`: the square root of `Λ / 3`. -/
theorem rate (Λ : ℝ) : 6 * (1 / 12) * √(Λ / (9 * (1 / 12))) = √(Λ / 3) := by
  rw [show Λ / (9 * (1 / 12)) = 2 ^ 2 * (Λ / 3) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring

#print axioms emerges
#print axioms rate
end Observed
