import Clock
import Never
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/- A field with finitely many momenta. Each momentum is one pair: one excitation
   shared by the two parts of the field. -/
namespace Modes
set_option linter.unusedSectionVars false
open Filter Topology Complex Shared Exact Clock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The states: an amplitude for each way to place one excitation per momentum
    in the first part (true) or the second (false). -/
abbrev States (ι : Type*) := EuclideanSpace ℂ (ι → Bool)

/-- Move the excitation with the momentum j to the other part. -/
def flip (j : ι) (σ : ι → Bool) : ι → Bool := Function.update σ j (!σ j)

theorem flip_flip (j : ι) (σ : ι → Bool) : flip j (flip j σ) = σ := by
  unfold flip; simp

def flips (j : ι) : Equiv.Perm (ι → Bool) := ⟨flip j, flip j, flip_flip j, flip_flip j⟩

/-- One for the first part, minus one for the second. -/
def side (j : ι) (σ : ι → Bool) : ℂ := if σ j then 1 else -1

theorem side_flip (j : ι) (σ : ι → Bool) : side j (flip j σ) = -side j σ := by
  unfold side flip; cases σ j <;> simp

/-- A number for each arrangement times a move. -/
noncomputable def act (c : (ι → Bool) → ℂ) (π : Equiv.Perm (ι → Bool)) : States ι →L[ℂ] States ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun σ => c σ * v (π σ)
      map_add' := fun v w => by ext σ; simp [mul_add]
      map_smul' := fun a v => by ext σ; simp; ring }

theorem act_apply (c : (ι → Bool) → ℂ) (π : Equiv.Perm (ι → Bool)) (v : States ι) (σ : ι → Bool) : act c π v σ = c σ * v (π σ) := rfl

theorem act_norm {c : (ι → Bool) → ℂ} (h : ∀ σ, ‖c σ‖ = 1) (π : Equiv.Perm (ι → Bool)) (v : States ι) : ‖act c π v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [act_apply, norm_mul, h, one_mul]
  exact Equiv.sum_comp π fun σ => ‖v σ‖ ^ 2

theorem act_sym {c : (ι → Bool) → ℂ} {π : Equiv.Perm (ι → Bool)} (h : ∀ σ, π (π σ) = σ) (hc : ∀ σ, star (c (π σ)) = c σ) : (act c π : States ι →ₗ[ℂ] States ι).IsSymmetric := fun v w => by
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, RCLike.inner_apply, act_apply, map_mul]
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have := hc σ
  rw [star_def] at this
  rw [h, this]; ring

/-- The move of the excitation, and the share of the first part minus that of
    the second. -/
noncomputable def move (j : ι) : States ι →L[ℂ] States ι := act (fun _ => 1) (flips j)
noncomputable def share (j : ι) : States ι →L[ℂ] States ι := act (side j) (Equiv.refl _)
/-- The flow from one part to the other. -/
noncomputable def flow (j : ι) : States ι →L[ℂ] States ι := act (fun σ => -I * side j σ) (flips j)

theorem side_norm (j : ι) (σ : ι → Bool) : ‖side j σ‖ = 1 := by unfold side; split <;> simp
theorem side_star (j : ι) (σ : ι → Bool) : star (side j σ) = side j σ := by unfold side; split <;> simp

theorem move_sym (j : ι) : (move j : States ι →ₗ[ℂ] States ι).IsSymmetric := act_sym (flip_flip j) fun _ => star_one _
theorem share_sym (j : ι) : (share j : States ι →ₗ[ℂ] States ι).IsSymmetric := act_sym (fun _ => rfl) (side_star j)
theorem flow_sym (j : ι) : (flow j : States ι →ₗ[ℂ] States ι).IsSymmetric := act_sym (flip_flip j) fun σ => by
  show star (-I * side j (flip j σ)) = _
  rw [star_mul', side_star, side_flip]; simp

/-- The momentum of the pair j at the size s, where κ is that at the size one. -/
noncomputable def mom (κ s : ℝ) : ℝ := κ * s ^ (-(2 / 3) : ℝ)

/-- **The energy of the field**, counted from its lowest value. The mass moves the
    excitation, and the momentum has opposite signs in the two parts. -/
noncomputable def energy (m : ℝ) (κ : ι → ℝ) (s : ℝ) : States ι →L[ℂ] States ι :=
  ∑ j, ((m : ℂ) • move j + (mom (κ j) s : ℂ) • share j + (Real.sqrt (m ^ 2 + mom (κ j) s ^ 2) : ℂ) • (1 : States ι →L[ℂ] States ι))

/-- What is left when the momenta have died out. -/
noncomputable def calm (m : ℝ) : States ι →L[ℂ] States ι := ∑ j : ι, ((m : ℂ) • move j + (m : ℂ) • (1 : States ι →L[ℂ] States ι))

theorem apply_sum {f : ι → States ι →L[ℂ] States ι} (v : States ι) (σ : ι → Bool) : (∑ j, f j) v σ = ∑ j, f j v σ := by
  rw [ContinuousLinearMap.sum_apply]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

theorem energy_apply (m : ℝ) (κ : ι → ℝ) (s : ℝ) (v : States ι) (σ : ι → Bool) :
    energy m κ s v σ = ∑ j, (m * v (flip j σ) + mom (κ j) s * (side j σ * v σ) + Real.sqrt (m ^ 2 + mom (κ j) s ^ 2) * v σ) := by
  rw [energy, apply_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, move, share, act_apply, one_mul]
  rfl

theorem calm_apply (m : ℝ) (v : States ι) (σ : ι → Bool) : calm m v σ = ∑ j, (m * v (flip j σ) + m * v σ) := by
  rw [calm, apply_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, move, act_apply, one_mul]
  rfl

/-! ## The energies are real, and the lowest is zero -/

theorem smul_sym {A : States ι →L[ℂ] States ι} (h : (A : States ι →ₗ[ℂ] States ι).IsSymmetric) (r : ℝ) : (((r : ℂ) • A : States ι →L[ℂ] States ι) : States ι →ₗ[ℂ] States ι).IsSymmetric := fun v w => by
  have := h v w
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smul_apply] at this ⊢
  rw [inner_smul_left, inner_smul_right, this, conj_ofReal]

theorem add_sym {A B : States ι →L[ℂ] States ι} (hA : (A : States ι →ₗ[ℂ] States ι).IsSymmetric) (hB : (B : States ι →ₗ[ℂ] States ι).IsSymmetric) :
    ((A + B : States ι →L[ℂ] States ι) : States ι →ₗ[ℂ] States ι).IsSymmetric := fun v w => by
  have h1 := hA v w
  have h2 := hB v w
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply] at h1 h2 ⊢
  rw [inner_add_left, inner_add_right, h1, h2]

theorem sum_sym {f : ι → States ι →L[ℂ] States ι} (h : ∀ j, (f j : States ι →ₗ[ℂ] States ι).IsSymmetric) :
    ((∑ j, f j : States ι →L[ℂ] States ι) : States ι →ₗ[ℂ] States ι).IsSymmetric := fun v w => by
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun j _ => h j v w

theorem one_sym : ((1 : States ι →L[ℂ] States ι) : States ι →ₗ[ℂ] States ι).IsSymmetric := fun _ _ => rfl

theorem energy_sym (m : ℝ) (κ : ι → ℝ) (s : ℝ) : (energy m κ s : States ι →ₗ[ℂ] States ι).IsSymmetric :=
  sum_sym fun j => add_sym (add_sym (smul_sym (move_sym j) _) (smul_sym (share_sym j) _)) (smul_sym one_sym _)

theorem calm_sym (m : ℝ) : ((calm m : States ι →L[ℂ] States ι) : States ι →ₗ[ℂ] States ι).IsSymmetric :=
  sum_sym fun j => add_sym (smul_sym (move_sym j) _) (smul_sym one_sym _)

/-- A state in which each pair has its own two amplitudes. -/
noncomputable def prod (w : ι → Bool → ℂ) : States ι := WithLp.toLp 2 fun σ => ∏ j, w j (σ j)

theorem prod_flip (w : ι → Bool → ℂ) (j : ι) (σ : ι → Bool) : ∃ r : ℂ, prod w σ = w j (σ j) * r ∧ prod w (flip j σ) = w j (!σ j) * r := by
  refine ⟨∏ i ∈ Finset.univ.erase j, w i (σ i), ?_, ?_⟩
  · exact (Finset.mul_prod_erase Finset.univ (fun i => w i (σ i)) (Finset.mem_univ j)).symm
  · show ∏ i, w i (flip j σ i) = _
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w i (flip j σ i)) (Finset.mem_univ j)]
    congr 1
    · simp [flip]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- **There is an empty state with the energy zero at each size.** -/
theorem empty {m : ℝ} (m0 : 0 < m) (κ : ι → ℝ) (s : ℝ) : ∃ v : States ι, v ≠ 0 ∧ energy m κ s v = 0 := by
  let ω : ι → ℝ := fun j => Real.sqrt (m ^ 2 + mom (κ j) s ^ 2)
  let w : ι → Bool → ℂ := fun j b => if b then (m : ℂ) else -((mom (κ j) s + ω j : ℝ) : ℂ)
  refine ⟨prod w, fun h => ?_, ?_⟩
  · have z : prod w (fun _ => true) = 0 := by rw [h]; rfl
    have : ∏ _j : ι, (m : ℂ) = 0 := z
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => ofReal_ne_zero.mpr m0.ne') this
  · ext σ
    rw [energy_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨r, h1, h2⟩ := prod_flip w j σ
    have sq : ((ω j : ℝ) : ℂ) * ω j = m ^ 2 + (mom (κ j) s : ℂ) ^ 2 := by
      have := Real.mul_self_sqrt (show 0 ≤ m ^ 2 + mom (κ j) s ^ 2 by positivity)
      exact_mod_cast this
    rw [h1, h2]
    show _ + _ + ((ω j : ℝ) : ℂ) * _ = 0
    unfold side
    cases σ j
    · show (m : ℂ) * ((m : ℂ) * r) + _ * (-1 * (-((mom (κ j) s + ω j : ℝ) : ℂ) * r)) + _ * (-((mom (κ j) s + ω j : ℝ) : ℂ) * r) = 0
      push_cast; linear_combination -r * sq
    · show (m : ℂ) * (-((mom (κ j) s + ω j : ℝ) : ℂ) * r) + _ * (1 * ((m : ℂ) * r)) + _ * ((m : ℂ) * r) = 0
      push_cast; ring

/-- **No state has less.** -/
theorem least {m : ℝ} (m0 : 0 < m) (κ : ι → ℝ) (s : ℝ) (v : States ι) : 0 ≤ (inner ℂ v (energy m κ s v)).re := by
  rw [energy, ContinuousLinearMap.sum_apply, inner_sum, re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  set ω := Real.sqrt (m ^ 2 + mom (κ j) s ^ 2) with hω
  have ω0 : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  set h : States ι →L[ℂ] States ι := (m : ℂ) • move j + (mom (κ j) s : ℂ) • share j + (ω : ℂ) • (1 : States ι →L[ℂ] States ι) with hh
  have sy : (h : States ι →ₗ[ℂ] States ι).IsSymmetric := add_sym (add_sym (smul_sym (move_sym j) _) (smul_sym (share_sym j) _)) (smul_sym one_sym _)
  have sq : ((ω : ℝ) : ℂ) * ω = m ^ 2 + (mom (κ j) s : ℂ) ^ 2 := by
    have := Real.mul_self_sqrt (show 0 ≤ m ^ 2 + mom (κ j) s ^ 2 by positivity)
    exact_mod_cast this
  have ap : ∀ (x : States ι) (σ : ι → Bool), h x σ = m * x (flip j σ) + mom (κ j) s * (side j σ * x σ) + ω * x σ := fun x σ => by
    simp only [hh, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, move, share, act_apply, one_mul]
    rfl
  have ss : ∀ σ : ι → Bool, side j σ * side j σ = 1 := fun σ => by unfold side; split <;> ring
  -- the square of h is 2ω times h
  have two : h (h v) = ((2 * ω : ℝ) : ℂ) • h v := by
    ext σ
    rw [PiLp.smul_apply, smul_eq_mul, ap, ap v σ, ap v (flip j σ), flip_flip, side_flip]
    push_cast
    linear_combination (mom (κ j) s : ℂ) ^ 2 * v σ * ss σ - v σ * sq
  have e : ((2 * ω : ℝ) : ℂ) * inner ℂ v (h v) = inner ℂ (h v) (h v) := by
    rw [← inner_smul_right, ← two]; exact (sy v (h v)).symm
  have r := congrArg Complex.re e
  rw [re_ofReal_mul] at r
  have n : (inner ℂ (h v) (h v)).re = ‖h v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (h v)
  rw [n] at r
  by_contra c
  push_neg at c
  nlinarith [sq_nonneg ‖h v‖]

/-- **The number of pairs.** For each set of momenta there is a state with these
    pairs, and at rest its energy is twice the mass for each pair. -/
theorem levels (m : ℝ) (S : Finset ι) : ∃ v : States ι, v ≠ 0 ∧ calm m v = ((2 * m * S.card : ℝ) : ℂ) • v := by
  let w : ι → Bool → ℂ := fun j b => if b then 1 else if j ∈ S then 1 else -1
  refine ⟨prod w, fun h => ?_, ?_⟩
  · have : prod w (fun _ => true) = 0 := by rw [h]; rfl
    simp [prod, w] at this
  · ext σ
    rw [calm_apply, PiLp.smul_apply, smul_eq_mul]
    have : ∀ j, (m : ℂ) * prod w (flip j σ) + m * prod w σ = if j ∈ S then 2 * m * prod w σ else 0 := fun j => by
      obtain ⟨r, h1, h2⟩ := prod_flip w j σ
      rw [h1, h2]
      by_cases js : j ∈ S <;> cases σ j <;> simp [w, js] <;> ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring

/-! ## The momenta die out -/

theorem op_le {A : States ι →L[ℂ] States ι} (h : ∀ v, ‖A v‖ = ‖v‖) : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun v => by rw [h, one_mul]

theorem share_le (j : ι) : ‖(share j : States ι →L[ℂ] States ι)‖ ≤ 1 := op_le (act_norm (side_norm j) _)

/-- The energy of the field goes to that of pairs at rest like s^(-2/3). -/
theorem near_calm {m : ℝ} (m0 : 0 ≤ m) (κ : ι → ℝ) {s : ℝ} (h : 1 ≤ s) : ‖energy m κ s - calm m‖ ≤ (∑ j, 2 * |κ j|) * s ^ (-(2 / 3) : ℝ) := by
  rw [energy, calm, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  have p : 0 ≤ s ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg (by linarith) _
  have a : |mom (κ j) s| = |κ j| * s ^ (-(2 / 3) : ℝ) := by rw [mom, abs_mul, abs_of_nonneg p]
  have b0 : m ≤ Real.sqrt (m ^ 2 + mom (κ j) s ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (mom (κ j) s)])
  have b1 : Real.sqrt (m ^ 2 + mom (κ j) s ^ 2) ≤ m + |mom (κ j) s| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_abs (mom (κ j) s), mul_nonneg m0 (abs_nonneg (mom (κ j) s))]
  have e : (m : ℂ) • move j + (mom (κ j) s : ℂ) • share j + (Real.sqrt (m ^ 2 + mom (κ j) s ^ 2) : ℂ) • (1 : States ι →L[ℂ] States ι) - ((m : ℂ) • move j + (m : ℂ) • (1 : States ι →L[ℂ] States ι)) =
      (mom (κ j) s : ℂ) • share j + ((Real.sqrt (m ^ 2 + mom (κ j) s ^ 2) - m : ℝ) : ℂ) • (1 : States ι →L[ℂ] States ι) := by push_cast; module
  rw [e]
  have n1 : ‖(mom (κ j) s : ℂ) • (share j : States ι →L[ℂ] States ι)‖ ≤ |mom (κ j) s| := by
    rw [norm_smul, norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (share_le j)
  have n2 : ‖((Real.sqrt (m ^ 2 + mom (κ j) s ^ 2) - m : ℝ) : ℂ) • (1 : States ι →L[ℂ] States ι)‖ ≤ |mom (κ j) s| := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (by linarith)]
    have := op_le (A := (1 : States ι →L[ℂ] States ι)) fun v => rfl
    exact (mul_le_of_le_one_right (by linarith) this).trans (by linarith)
  refine (norm_add_le _ _).trans ?_
  linarith

/-! ## The excitation of a pair swings -/

/-- How a mean value changes under Schrödinger's equation. -/
theorem rate {H A C : States ι →L[ℂ] States ι} (sa : (H : States ι →ₗ[ℂ] States ι).IsSymmetric) (c : ∀ v, I • (H (A v) - A (H v)) = C v) (u : States ι) (t : ℝ) :
    HasDerivAt (fun t => inner ℂ (turn H t u) (A (turn H t u))) (inner ℂ (turn H t u) (C (turn H t u))) t := by
  have d := schroedinger H u t
  have dA : HasDerivAt (fun t => A (turn H t u)) (A (-(I • H (turn H t u)))) t := by
    simpa using applied (hasDerivAt_const t A) d
  convert d.inner ℂ dA using 1
  have s : inner ℂ (H (turn H t u)) (A (turn H t u)) = inner ℂ (turn H t u) (H (A (turn H t u))) := sa _ _
  rw [← c, map_neg, map_smul, inner_neg_right, inner_neg_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_sub_right, s, conj_I]
  ring

theorem flip_comm {i j : ι} (h : i ≠ j) (σ : ι → Bool) : flip i (flip j σ) = flip j (flip i σ) := by
  unfold flip
  rw [Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_comm h]

theorem side_other {i j : ι} (h : i ≠ j) (σ : ι → Bool) : side j (flip i σ) = side j σ := by
  unfold side flip; rw [Function.update_of_ne h.symm]

theorem share_flow (m : ℝ) (j : ι) (v : States ι) : I • (calm m (share j v) - share j (calm m v)) = (((2 * m : ℝ) : ℂ) • flow j) v := by
  ext σ
  have : ∀ i, I * ((m * share j v (flip i σ) + m * share j v σ) - side j σ * (m * v (flip i σ) + m * v σ)) = if i = j then ((2 * m : ℝ) : ℂ) * flow j v σ else 0 := fun i => by
    by_cases h : i = j
    · subst h
      simp only [share, flow, act_apply, side_flip, Equiv.refl_apply, if_true]
      show _ = _ * (_ * v (flip i σ))
      push_cast; ring
    · simp only [share, act_apply, side_other h, Equiv.refl_apply, h, if_false]; ring
  calc I * (calm m (share j v) σ - side j σ * calm m v σ) = ∑ i, I * ((m * share j v (flip i σ) + m * share j v σ) - side j σ * (m * v (flip i σ) + m * v σ)) := by
        rw [calm_apply, calm_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ((2 * m : ℝ) : ℂ) * flow j v σ := by rw [Finset.sum_congr rfl fun i _ => this i]; simp

theorem flow_share (m : ℝ) (j : ι) (v : States ι) : I • (calm m (flow j v) - flow j (calm m v)) = (((-(2 * m) : ℝ) : ℂ) • share j) v := by
  ext σ
  have : ∀ i, I * ((m * flow j v (flip i σ) + m * flow j v σ) - -I * side j σ * (m * v (flip i (flip j σ)) + m * v (flip j σ))) = if i = j then ((-(2 * m) : ℝ) : ℂ) * share j v σ else 0 := fun i => by
    by_cases h : i = j
    · subst h
      simp only [share, flow, act_apply, side_flip, Equiv.refl_apply, if_true]
      show I * ((m * (-I * -side i σ * v (flip i (flip i σ))) + m * (-I * side i σ * v (flip i σ))) - _) = _
      rw [flip_flip]
      push_cast; linear_combination (2 * m * side i σ * v σ) * I_sq
    · simp only [flow, act_apply, side_other h, h, if_false]
      show I * ((m * (-I * side j σ * v (flip j (flip i σ))) + m * (-I * side j σ * v (flip j σ))) - _) = _
      rw [flip_comm h]; ring
  calc I * (calm m (flow j v) σ - -I * side j σ * calm m v (flip j σ)) = ∑ i, I * ((m * flow j v (flip i σ) + m * flow j v σ) - -I * side j σ * (m * v (flip i (flip j σ)) + m * v (flip j σ))) := by
        rw [calm_apply, calm_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ((-(2 * m) : ℝ) : ℂ) * share j v σ := by rw [Finset.sum_congr rfl fun i _ => this i]; simp

/-- The mean share of the first part minus that of the second, and the mean
    flow, in the state u of the field. -/
noncomputable def mean (A : States ι →L[ℂ] States ι) (u : States ι) : ℝ := (inner ℂ u (A u)).re

/-- **Under Schrödinger's equation the share swings** with twice the mass. -/
theorem swing (m : ℝ) (j : ι) (u : States ι) (t : ℝ) :
    mean (share j) (turn (calm m) t u) = mean (share j) u * Real.cos (2 * m * t) + mean (flow j) u * Real.sin (2 * m * t) := by
  let f : ℝ → ℝ := fun t => mean (share j) (turn (calm m) t u)
  let g : ℝ → ℝ := fun t => mean (flow j) (turn (calm m) t u)
  have re : ∀ {f : ℝ → ℂ} {f' : ℂ} {s : ℝ}, HasDerivAt f f' s → HasDerivAt (fun s => (f s).re) f'.re s := fun h =>
    reCLM.hasFDerivAt.comp_hasDerivAt _ h
  have df : ∀ t, HasDerivAt f (2 * m * g t) t := fun t => by
    have := re (rate (calm_sym m) (share_flow m j) u t)
    convert this using 1
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, re_ofReal_mul]; rfl
  have dg : ∀ t, HasDerivAt g (-(2 * m) * f t) t := fun t => by
    have := re (rate (calm_sym m) (flow_share m j) u t)
    convert this using 1
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, re_ofReal_mul]; rfl
  have dc : ∀ t, HasDerivAt (fun t => Real.cos (2 * m * t)) (-Real.sin (2 * m * t) * (2 * m)) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (2 * m)).cos
  have ds : ∀ t, HasDerivAt (fun t => Real.sin (2 * m * t)) (Real.cos (2 * m * t) * (2 * m)) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (2 * m)).sin
  have c1 : ∀ t, HasDerivAt (fun t => f t * Real.cos (2 * m * t) - g t * Real.sin (2 * m * t)) 0 t := fun t => by
    convert ((df t).mul (dc t)).sub ((dg t).mul (ds t)) using 1; ring
  have c2 : ∀ t, HasDerivAt (fun t => f t * Real.sin (2 * m * t) + g t * Real.cos (2 * m * t)) 0 t := fun t => by
    convert ((df t).mul (ds t)).add ((dg t).mul (dc t)) using 1; ring
  have k1 := is_const_of_deriv_eq_zero (fun t => (c1 t).differentiableAt) (fun t => (c1 t).deriv) t 0
  have k2 := is_const_of_deriv_eq_zero (fun t => (c2 t).differentiableAt) (fun t => (c2 t).deriv) t 0
  have f0 : f 0 = mean (share j) u := by simp only [f, turn_zero]; rfl
  have g0 : g 0 = mean (flow j) u := by simp only [g, turn_zero]; rfl
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, zero_add, f0, g0] at k1 k2
  have p := Real.sin_sq_add_cos_sq (2 * m * t)
  show f t = _
  linear_combination -f t * p + Real.cos (2 * m * t) * k1 + Real.sin (2 * m * t) * k2

/-- A swing has no limit unless it is zero. -/
theorem no_limit {a b ω L : ℝ} (ω0 : 0 < ω) (h : Tendsto (fun t => a * Real.cos (ω * t) + b * Real.sin (ω * t)) atTop (𝓝 L)) : a = 0 ∧ b = 0 := by
  have shift : ∀ c : ℝ, Tendsto (fun t => a * Real.cos (ω * t + c) + b * Real.sin (ω * t + c)) atTop (𝓝 L) := fun c => by
    refine (h.comp (tendsto_atTop_add_const_right atTop (c / ω) tendsto_id)).congr fun t => ?_
    have : ω * (t + c / ω) = ω * t + c := by field_simp
    simp only [Function.comp, id, this]
  have h1 := shift Real.pi
  simp only [Real.cos_add_pi, Real.sin_add_pi] at h1
  have L0 : L = 0 := by
    have := tendsto_nhds_unique (h1.congr fun t => (by ring : _ = -(a * Real.cos (ω * t) + b * Real.sin (ω * t)))) h.neg
    linarith
  have h2 := shift (Real.pi / 2)
  simp only [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h2
  have sq := (h.pow 2).add (h2.pow 2)
  have c : a ^ 2 + b ^ 2 = L ^ 2 + L ^ 2 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) sq
    linear_combination -(a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq (ω * t)
  rw [L0] at c
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

#print axioms act_sym
#print axioms flow_sym
#print axioms energy_sym
#print axioms empty
#print axioms least
#print axioms levels
#print axioms near_calm
#print axioms swing
#print axioms no_limit
end Modes
