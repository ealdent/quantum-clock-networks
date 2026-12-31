import Commontime

/- **A body with infinitely many levels.** The body `Q` is any Hilbert space. Its levels `u n` are orthonormal, and the level `n` has the energy `e n`. The energies need not be bounded, so there is no energy operator on all of `Q`. Here are the tools that work with finitely many levels at a time: the step from one level to another (`hop`), the part of a state within finitely many levels (`within`), and the energy of finitely many levels (`energy`). What an operator does to a state within the levels `F` can be read off from the steps between these levels, as far as the result lies within `F` (`hops_see`). Each step has a rate, whatever the other energies are (`hop_rate`). -/
namespace Manylevels
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn turn_norm turn_add)
open Friedmann (step step_at)
open Standstill Pushed Bodylaw
open Onlyeven (Inside)
open Restless (through)

section algebra
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {ι : Type*} {u : ι → Q} {e : ι → ℝ}

/-- **The step from the level `m` to the level `n`.** -/
noncomputable def hop (u : ι → Q) (n m : ι) : Q →L[ℂ] Q := step (u m) (u n)

theorem hop_at (n m : ι) (x : Q) : hop u n m x = ⟪u m, x⟫_ℂ • u n := step_at _ _ _

/-- **The part of a state within the levels `F`.** -/
noncomputable def within (u : ι → Q) (F : Finset ι) : Q →L[ℂ] Q := ∑ n ∈ F, step (u n) (u n)

theorem within_at (F : Finset ι) (x : Q) : within u F x = ∑ n ∈ F, ⟪u n, x⟫_ℂ • u n := by
  rw [within, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ => step_at _ _ _

/-- **The energy of the levels `F`.** It is zero on all other levels. -/
noncomputable def energy (u : ι → Q) (e : ι → ℝ) (F : Finset ι) : Q →L[ℂ] Q := ∑ n ∈ F, (e n : ℂ) • step (u n) (u n)

theorem energy_at (F : Finset ι) (x : Q) : energy u e F x = ∑ n ∈ F, ((e n : ℂ) * ⟪u n, x⟫_ℂ) • u n := by
  rw [energy, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ => by rw [ContinuousLinearMap.smul_apply, step_at, smul_smul]

variable (hu : Orthonormal ℂ u)
include hu

theorem level_inner [DecidableEq ι] (n m : ι) : ⟪u n, u m⟫_ℂ = if n = m then 1 else 0 := orthonormal_iff_ite.mp hu n m

theorem inner_within {F : Finset ι} {m : ι} (hm : m ∈ F) (x : Q) : ⟪u m, within u F x⟫_ℂ = ⟪u m, x⟫_ℂ := by
  classical
  rw [within_at, inner_sum]
  simp only [inner_smul_right, level_inner hu, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos hm]

theorem inner_without {F : Finset ι} {m : ι} (hm : m ∉ F) (x : Q) : ⟪u m, within u F x⟫_ℂ = 0 := by
  classical
  rw [within_at, inner_sum]
  simp only [inner_smul_right, level_inner hu, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_neg hm]

/-- A larger set of levels keeps what is within a smaller one. -/
theorem within_within {F F' : Finset ι} (sub : F ⊆ F') (x : Q) : within u F' (within u F x) = within u F x := by
  classical
  rw [within_at, within_at F x]
  refine (Finset.sum_subset sub fun n _ hn => ?_).symm.trans (Finset.sum_congr rfl fun n hn => ?_)
  · rw [← within_at, inner_without hu hn, zero_smul]
  · rw [← within_at, inner_within hu hn]

theorem within_level {F : Finset ι} {n : ι} (hn : n ∈ F) : within u F (u n) = u n := by
  classical
  rw [within_at]
  simp only [level_inner hu, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq', if_pos hn]

/-- The squared length of the part within `F`. -/
theorem within_sq (F : Finset ι) (x : Q) : ‖within u F x‖ ^ 2 = ∑ n ∈ F, ‖⟪u n, x⟫_ℂ‖ ^ 2 := by
  have e : ⟪within u F x, within u F x⟫_ℂ = ∑ n ∈ F, conj ⟪u n, x⟫_ℂ * ⟪u n, x⟫_ℂ := by
    nth_rewrite 1 [within_at]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun n hn => by rw [inner_smul_left, inner_within hu hn]
  have k : ((‖within u F x‖ ^ 2 : ℝ) : ℂ) = ((∑ n ∈ F, ‖⟪u n, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Strength.sq_inner, e]
    exact Finset.sum_congr rfl fun n _ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  exact_mod_cast k

/-- More levels hold more of a state. -/
theorem within_mono {F F' : Finset ι} (sub : F ⊆ F') (x : Q) : ‖within u F x‖ ≤ ‖within u F' x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [within_sq hu, within_sq hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _

theorem within_le (F : Finset ι) (x : Q) : ‖within u F x‖ ≤ ‖x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [within_sq hu]
  exact hu.sum_inner_products_le x

/-- The part within `F` is at most the sum of its parts in the single levels. -/
theorem within_sum (F : Finset ι) (x : Q) : ‖within u F x‖ ≤ ∑ n ∈ F, ‖⟪u n, x⟫_ℂ‖ := by
  rw [within_at]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_smul, hu.1 n, mul_one]

theorem inner_level_le (n : ι) (x : Q) : ‖⟪u n, x⟫_ℂ‖ ≤ ‖x‖ := (norm_inner_le_norm _ _).trans_eq (by rw [hu.1 n, one_mul])

theorem hop_small (n m : ι) : ‖hop u n m‖ ≤ 1 := basis_small (hu.1 m) (hu.1 n)

theorem energy_level {F : Finset ι} {n : ι} (hn : n ∈ F) : energy u e F (u n) = (e n : ℂ) • u n := by
  classical
  rw [energy_at]
  simp only [level_inner hu, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq', if_pos hn]

theorem inner_energy {F : Finset ι} {m : ι} (hm : m ∈ F) (x : Q) : ⟪u m, energy u e F x⟫_ℂ = (e m : ℂ) * ⟪u m, x⟫_ℂ := by
  classical
  rw [energy_at, inner_sum]
  simp only [inner_smul_right, level_inner hu, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos hm]

/-- What the energy does to a step between two of its levels. -/
theorem acts_energy {F : Finset ι} {n m : ι} (hn : n ∈ F) (hm : m ∈ F) : acts (energy u e F) (hop u n m) = ((e n : ℂ) - (e m : ℂ)) • hop u n m := ContinuousLinearMap.ext fun x => by
  have c : ⟪u m, x⟫_ℂ * (e n : ℂ) = (e n : ℂ) * ⟪u m, x⟫_ℂ := mul_comm _ _
  rw [acts, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, hop_at, hop_at, map_smul, energy_level hu hn, inner_energy hu hm, sub_smul]
  simp only [smul_smul, c]

/-- The energy of more levels does the same to a state within fewer levels. -/
theorem energy_more {F F' : Finset ι} (sub : F ⊆ F') {q : Q} (hq : within u F q = q) : energy u e F' q = energy u e F q := by
  rw [energy_at, energy_at]
  refine (Finset.sum_subset sub fun n _ hn => ?_).symm
  rw [← hq, inner_without hu hn, mul_zero, zero_smul]

/-- The energy of the levels `F` leads into these levels. -/
theorem within_energy {F F' : Finset ι} (sub : F ⊆ F') (x : Q) : within u F' (energy u e F x) = energy u e F x := by
  rw [energy_at, map_sum]
  exact Finset.sum_congr rfl fun n hn => by rw [map_smul, within_level hu (sub hn)]

/-- **The steps between the levels see what an operator does within these levels.** The state `q` lies within the levels `F`. Then the part within `F` of what `A` does to `q` is at most the sum of what `A` does to the means of the steps between the levels of `F`. -/
theorem hops_see {F : Finset ι} {q : Q} (hq : within u F q = q) (one : ‖q‖ = 1) (A : Q →L[ℂ] Q) : ‖within u F (pushed A q)‖ ≤ ∑ n ∈ F, ∑ m ∈ F, ‖⟪q, acts A (hop u n m) q⟫_ℂ‖ := by
  have hq' : ∑ n ∈ F, ⟪u n, q⟫_ℂ • u n = q := (within_at F q).symm.trans hq
  have each : ∀ n m, ⟪q, acts A (hop u n m) q⟫_ℂ = ⟪u m, q⟫_ℂ * ⟪q, A (u n)⟫_ℂ - ⟪u m, A q⟫_ℂ * ⟪q, u n⟫_ℂ := fun n m => by
    rw [acts, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hop_at, hop_at, map_smul, inner_sub_right, inner_smul_right, inner_smul_right]
  have e1 : ⟪q, A q⟫_ℂ = ∑ n ∈ F, ⟪u n, q⟫_ℂ * ⟪q, A (u n)⟫_ℂ := by
    calc ⟪q, A q⟫_ℂ = ⟪q, A (∑ n ∈ F, ⟪u n, q⟫_ℂ • u n)⟫_ℂ := by rw [hq']
      _ = _ := by
        rw [map_sum, inner_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [map_smul, inner_smul_right]
  have e2 : (1 : ℂ) = ∑ n ∈ F, ⟪u n, q⟫_ℂ * ⟪q, u n⟫_ℂ := by
    calc (1 : ℂ) = ⟪q, ∑ n ∈ F, ⟪u n, q⟫_ℂ • u n⟫_ℂ := by rw [hq', inner_self_eq_norm_sq_to_K, one]; simp
      _ = _ := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [inner_smul_right]
  have key : ∀ m, ⟪u m, pushed A q⟫_ℂ = -∑ n ∈ F, ⟪u n, q⟫_ℂ * ⟪q, acts A (hop u n m) q⟫_ℂ := fun m => by
    have s1 : ∑ n ∈ F, ⟪u n, q⟫_ℂ * (⟪u m, q⟫_ℂ * ⟪q, A (u n)⟫_ℂ) = ⟪u m, q⟫_ℂ * ⟪q, A q⟫_ℂ := by
      rw [e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    have s2 : ∑ n ∈ F, ⟪u n, q⟫_ℂ * (⟪u m, A q⟫_ℂ * ⟪q, u n⟫_ℂ) = ⟪u m, A q⟫_ℂ := by
      have : ⟪u m, A q⟫_ℂ * ∑ n ∈ F, ⟪u n, q⟫_ℂ * ⟪q, u n⟫_ℂ = ⟪u m, A q⟫_ℂ := by rw [← e2, mul_one]
      refine Eq.trans ?_ this
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    simp only [each, mul_sub, Finset.sum_sub_distrib]
    rw [s1, s2, pushed, inner_sub_right, inner_smul_right]
    ring
  refine (within_sum hu F _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [key, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((inner_level_le hu n q).trans_eq one)

end algebra

section basis
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {ι : Type*}

/-- **Every state lies within finitely many levels, up to any error,** if the levels are a basis: they are orthonormal, and only the zero state is at right angles to all of them. -/
theorem fills {u : ι → Q} (hu : Orthonormal ℂ u) (total : ∀ x : Q, (∀ n, ⟪u n, x⟫_ℂ = 0) → x = 0) (x : Q) {ε : ℝ} (ε0 : 0 < ε) : ∃ F₀ : Finset ι, ∀ F, F₀ ⊆ F → ‖x - within u F x‖ < ε := by
  classical
  have sm : Summable fun n => ⟪u n, x⟫_ℂ • u n := by
    rw [summable_iff_vanishing_norm]
    intro δ δ0
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (hu.inner_products_summable x) (δ ^ 2) (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    have k := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← within_sq hu] at k
    rw [← within_at]
    exact (abs_lt_of_sq_lt_sq' k δ0.le).2
  have iy : ∀ m, ⟪u m, ∑' n, ⟪u n, x⟫_ℂ • u n⟫_ℂ = ⟪u m, x⟫_ℂ := fun m => by
    have h1 := (innerSL ℂ (u m)).hasSum sm.hasSum
    simp only [innerSL_apply] at h1
    have h2 : HasSum (fun n => ⟪u m, ⟪u n, x⟫_ℂ • u n⟫_ℂ) ⟪u m, x⟫_ℂ := by
      have h3 : HasSum (fun n => ⟪u m, ⟪u n, x⟫_ℂ • u n⟫_ℂ) ⟪u m, ⟪u m, x⟫_ℂ • u m⟫_ℂ := hasSum_single m fun n hn => by
        show ⟪u m, ⟪u n, x⟫_ℂ • u n⟫_ℂ = 0
        rw [inner_smul_right, level_inner hu, if_neg (Ne.symm hn), mul_zero]
      rwa [inner_smul_right, level_inner hu, if_pos rfl, mul_one] at h3
    exact h1.unique h2
  have e : x = ∑' n, ⟪u n, x⟫_ℂ • u n := sub_eq_zero.mp (total _ fun n => by rw [inner_sub_right, iy, sub_self])
  have hs := sm.hasSum
  rw [← e] at hs
  obtain ⟨F₀, h⟩ := Metric.tendsto_atTop.mp hs ε ε0
  refine ⟨F₀, fun F sub => ?_⟩
  have := h F sub
  rw [dist_comm, dist_eq_norm] at this
  rwa [within_at]

theorem within_star {u : ι → Q} (F : Finset ι) : adjoint (within u F) = within u F := by
  rw [within, map_sum]
  exact Finset.sum_congr rfl fun n _ => Ownstate.step_self _

end basis

section rates
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {ι : Type*} {u : ι → Q} {e : ι → ℝ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q}

/-- **The law of the body alone turns each level at its energy.** Nothing else is asked of the law, and the energies can be any real numbers. -/
def Turns (u : ι → Q) (e : ι → ℝ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) : Prop := ∀ t n, P t (u n) = turn (-(e n) * t) • u n

omit [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] in
theorem turn_conj (θ : ℝ) : conj (turn θ) = turn (-θ) := by
  rw [turn, turn, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf

omit [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] in
theorem turn_back (θ : ℝ) : turn θ * turn (-θ) = 1 := by rw [← turn_add, neg_add_cancel, turn_zero]

omit [CompleteSpace Q] in
theorem Turns.back (h : Turns u e P) (t : ℝ) (n : ι) : (P t).symm (u n) = turn (e n * t) • u n := by
  apply (P t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, h, smul_smul, neg_mul, turn_back, one_smul]

omit [CompleteSpace Q] in
/-- The law of the body alone only turns a step between two levels. -/
theorem carried_hop (h : Turns u e P) (n m : ι) (t : ℝ) : carried P (hop u n m) t = turn ((e n - e m) * t) • hop u n m := ContinuousLinearMap.ext fun x => by
  have i : ⟪u m, P t x⟫_ℂ = turn (-(e m * t)) * ⟪u m, x⟫_ℂ := by
    rw [← LinearIsometryEquiv.inner_map_map (P t).symm, LinearIsometryEquiv.symm_apply_apply, h.back, inner_smul_left, turn_conj]
  rw [carried_at, hop_at, map_smul, h.back, i, ContinuousLinearMap.smul_apply, hop_at, smul_smul, smul_smul, show (e n - e m) * t = e n * t + -(e m * t) by ring, turn_add]
  congr 1
  ring

omit [CompleteSpace Q] in
/-- **A step between two levels has a rate.** It is the rate that the energy of finitely many levels gives, if both levels are among them. -/
theorem hop_rate (hu : Orthonormal ℂ u) (h : Turns u e P) {F : Finset ι} {n m : ι} (hn : n ∈ F) (hm : m ∈ F) : Rate P (hop u n m) (Complex.I • acts (energy u e F) (hop u n m)) := fun t => by
  have c : ∀ t, carried P (Complex.I • acts (energy u e F) (hop u n m)) t = (Complex.I * ((e n - e m : ℝ) : ℂ) * turn ((e n - e m) * t)) • hop u n m := fun t => ContinuousLinearMap.ext fun x => by
    have k := congrArg (fun A : Q →L[ℂ] Q => A x) (carried_hop h n m t)
    simp only [carried_at, ContinuousLinearMap.smul_apply] at k
    rw [carried_at, acts_energy hu hn hm, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul, map_smul, k, ContinuousLinearMap.smul_apply, smul_smul, smul_smul]
    push_cast
    ring_nf
  rw [c, show carried P (hop u n m) = fun t => turn ((e n - e m) * t) • hop u n m from funext (carried_hop h n m)]
  exact (Anyroom.turn_moves (e n - e m) t).smul_const (hop u n m)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- A rate of the body is a rate in the larger thing, if the body goes by its own law there. -/
theorem rate_inside (hE : Inside E) (free : Free E P R) {B C : Q →L[ℂ] Q} (r : Rate P B C) : Rate R (E B) (E C) := fun t => by
  rw [free.carried, show carried R (E B) = fun t => E (carried P B t) from funext fun t => free.carried B t]
  exact through hE.add hE.smul hE.small (r t)

end rates

#print axioms hop_at
#print axioms within_at
#print axioms energy_at
#print axioms level_inner
#print axioms inner_within
#print axioms inner_without
#print axioms within_within
#print axioms within_level
#print axioms within_sq
#print axioms within_mono
#print axioms within_le
#print axioms within_sum
#print axioms inner_level_le
#print axioms hop_small
#print axioms energy_level
#print axioms inner_energy
#print axioms acts_energy
#print axioms energy_more
#print axioms within_energy
#print axioms hops_see
#print axioms fills
#print axioms within_star
#print axioms turn_conj
#print axioms turn_back
#print axioms Turns.back
#print axioms carried_hop
#print axioms hop_rate
#print axioms rate_inside
end Manylevels
