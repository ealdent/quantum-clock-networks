import Refined

/- **The quantum theory of waves with heavy clocks between them.** The waves live on `n` rings between the axis and a mirror. On each ring there may be clocks with a rest mass. The energy of the whole is the opposite of the speed of light at the mirror, times the square of the scale. This speed is lowered by the energy of the waves, and by the rest mass of each clock times the rate at its place. The file defines the quantum motion for this energy, and the operators for the rates of clocks on the rings. It proves that a quantum state follows each smooth motion that nearly obeys the law of the rings. -/
namespace Ringed
open Finset hiding ext
open Filter Topology Escort Rings Sturdy Refined Joined Followed Fading Portrait Answers
open scoped ComplexConjugate InnerProductSpace

section form
variable (d : ℝ) {n : ℕ}

theorem ext_sum (x : Fin n → ℝ) (k : ℕ) : ext x k = ∑ i, x i * ext (Pi.single i 1) k := by
  classical
  by_cases h : k < n
  · simp only [ext, dif_pos h, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp
  · simp [ext, h]

theorem ext_sub (x y : Fin n → ℝ) (k : ℕ) : ext (x - y) k = ext x k - ext y k := by
  unfold ext
  split_ifs
  · rfl
  · rw [sub_zero]

/-- The change of the wave from the ring `k` to the next one. -/
noncomputable def step (x : Fin n → ℝ) (k : ℕ) : ℝ := ext x (k + 1) - ext x k

theorem step_sum (x : Fin n → ℝ) (k : ℕ) : step x k = ∑ i, x i * step (Pi.single i 1) k := by
  rw [step, ext_sum x (k + 1), ext_sum x k, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [step, mul_sub]

/-- The energy norm of the heights as a matrix. -/
noncomputable def form (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑ k ∈ range n, (((k : ℝ) + 1) * step (Pi.single i 1) k * step (Pi.single j 1) k + wt d k * ext (Pi.single i 1) k * ext (Pi.single j 1) k)

theorem form_pair (x y : Fin n → ℝ) : ∑ i, ∑ j, form d n i j * x i * y j = ∑ k ∈ range n, (((k : ℝ) + 1) * step x k * step y k + wt d k * ext x k * ext y k) := by
  have a : ∀ i j, form d n i j * x i * y j = ∑ k ∈ range n, (((k : ℝ) + 1) * ((x i * step (Pi.single i 1) k) * (y j * step (Pi.single j 1) k)) + wt d k * ((x i * ext (Pi.single i 1) k) * (y j * ext (Pi.single j 1) k))) := fun i j => by
    rw [form, sum_mul, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  simp only [a]
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [step_sum x k, step_sum y k, ext_sum x k, ext_sum y k, mul_assoc, mul_assoc, sum_mul_sum, sum_mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]

theorem form_gap (ξ η : Fin n → ℝ) : gap (fun i : Fin n => wt d i) (form d n) ξ η = norm2 d n (ext ξ) (ext η) := by
  rw [gap, form_pair, norm2, show ∑ i : Fin n, wt d i * η i ^ 2 = ∑ k ∈ range n, wt d k * ext η k ^ 2 by
    rw [← Fin.sum_univ_eq_sum_range (fun k => wt d k * ext η k ^ 2)]
    exact sum_congr rfl fun i _ => by rw [ext_in], ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [step]; ring

variable {d}

theorem keys (d0 : 0 < d) (n : ℕ) : Nonempty (Key (fun i : Fin n => wt d i) (form d n)) := by
  refine key (a := fun i : Fin n => wt d i) (fun i => wt_pos d0 i) (fun i j => sum_congr rfl fun k _ => by ring) fun x => ?_
  rw [form_pair d x x, ← Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) + 1) * step x k * step x k + wt d k * ext x k * ext x k)]
  refine sum_le_sum fun i _ => ?_
  rw [ext_in]
  have : 0 ≤ ((i : ℕ) + 1 : ℝ) * (step x i * step x i) := mul_nonneg (by positivity) (mul_self_nonneg _)
  linarith

/-- The normal modes of the rings. -/
noncomputable def tuned (d0 : 0 < d) (n : ℕ) : Key (fun i : Fin n => wt d i) (form d n) := Classical.choice (keys d0 n)
end form

section linear
variable {ι : Type*} [Fintype ι]

theorem times_add {F G : (ι → ℂ) → ℂ} (hF : Mild F) (hG : Mild G) (h : Mild fun z => F z + G z) (x : Canvas ι) : times _ h x = times F hF x + times G hG x := by
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [times_is h x, times_is hF x, times_is hG x, MeasureTheory.Lp.coeFn_add (times F hF x) (times G hG x)] with z a b c e
  rw [a, e, Pi.add_apply, b, c, add_mul]

theorem seen_add {F G : (ι → ℂ) → ℂ} (hF : Mild F) (hG : Mild G) (h : Mild fun z => F z + G z) : seen _ h = seen F hF + seen G hG := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [seen_field, ContinuousLinearMap.add_apply, inner_add_right, seen_field, seen_field, times_add hF hG, inner_add_right]

omit [Fintype ι] in
theorem mild_sum {κ : Type*} (S : Finset κ) {F : κ → (ι → ℂ) → ℂ} (hF : ∀ k, Mild (F k)) (c : κ → ℂ) : Mild fun z => ∑ k ∈ S, c k * F k z := by
  choose C hC using fun k => (hF k).2
  refine ⟨continuous_finset_sum _ fun k _ => continuous_const.mul (hF k).1, ∑ k ∈ S, ‖c k‖ * C k, fun z => (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC k z) (norm_nonneg _)

/-- The operator of a sum is the sum of the operators. -/
theorem seen_sum {κ : Type*} (S : Finset κ) {F : κ → (ι → ℂ) → ℂ} (hF : ∀ k, Mild (F k)) (c : κ → ℂ) : seen _ (mild_sum S hF c) = ∑ k ∈ S, c k • seen (F k) (hF k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    rw [seen_inner, sum_empty, ContinuousLinearMap.zero_apply, inner_zero_right]
    simp only [sum_empty, zero_mul, mul_zero, MeasureTheory.integral_zero]
  | insert k S hk ih =>
    have a : Mild fun z => c k * F k z := by simpa using mild_sum {k} hF c
    have b : Mild fun z => c k * F k z + ∑ k ∈ S, c k * F k z := by simpa only [sum_insert hk] using mild_sum (insert k S) hF c
    rw [sum_insert hk, ← ih, ← seen_scale (hF k) (c k) a, ← seen_add a (mild_sum S hF c) b]
    congr 1
    funext z
    rw [sum_insert hk]

theorem seen_split {κ : Type*} (S : Finset κ) {F F₀ : (ι → ℂ) → ℂ} {G : κ → (ι → ℂ) → ℂ} (hF : Mild F) (h₀ : Mild F₀) (hG : ∀ k, Mild (G k)) (c : κ → ℂ) (e : F = fun z => F₀ z + ∑ k ∈ S, c k * G k z) : seen F hF = seen F₀ h₀ + ∑ k ∈ S, c k • seen (G k) (hG k) := by
  subst e
  exact (seen_add h₀ (mild_sum S hG c) hF).trans (congrArg (seen F₀ h₀ + ·) (seen_sum S hG c))
end linear

section theory
variable {d : ℝ} (d0 : 0 < d) (n : ℕ) (m : ℕ → ℝ) (s : ℝ)

/-- **The motion of the waves**, with heavy clocks that rest on the rings. -/
noncomputable def sea : Motion (State (Fin n)) := ride (tuned d0 n) (rings_force (n := n) d0 m).calm s

/-- The operator for the rate of a clock on the ring `i`. -/
noncomputable def rateOp {i : ℕ} (hi : i ≤ n) : State (Fin n) →L[ℂ] State (Fin n) := shown (tuned d0 n) s _ (slow_calm (n := n) d0 hi)

include d0 in
theorem light_calm : Calm fun ψ p : Fin n → ℝ => speed d n m (ext ψ) (ext p) n := by
  obtain ⟨c, C, h⟩ := (rings_force (n := n) d0 m).calm
  refine ⟨speed_flows n, C, fun ψ p => ?_⟩
  have k : |cost d n m (ext ψ) (ext p)| ≤ C := h ψ p
  rwa [cost, abs_neg] at k

/-- The operator for the speed of light at the mirror. -/
noncomputable def lightOp : State (Fin n) →L[ℂ] State (Fin n) := shown (tuned d0 n) s _ (light_calm d0 n m)

omit d0 in
theorem axis_calm (d0 : 0 < d) : Calm fun ψ p : Fin n → ℝ => Real.exp (-above d n (ext ψ) (ext p) 0) :=
  ⟨Real.continuous_exp.comp (above_flows 0).neg, 1, fun ψ p => by
    show |Real.exp _| ≤ 1
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (above_pos d0 _ _ _))⟩

/-- **How the rest masses enter.** The speed of light at the mirror is the rate on the axis, less the rest mass of the clocks on each ring times the rate there. So a rest mass enters the total energy in the same way as the energy of a dial: each is multiplied by the rate at its place. -/
theorem light_parts : lightOp d0 n m s = shown (tuned d0 n) s _ (axis_calm n d0) + ∑ i : Fin n, (-m i : ℂ) • rateOp d0 n s i.2.le := by
  refine seen_split univ ((light_calm d0 n m).mild (tuned d0 n) s) ((axis_calm n d0).mild (tuned d0 n) s) (fun i : Fin n => (slow_calm (n := n) d0 i.2.le).mild (tuned d0 n) s) (fun i => (-m i : ℂ)) (funext fun z => ?_)
  rw [speed, ← Fin.sum_univ_eq_sum_range (fun i => m i * slow d n _ _ i) n, Complex.ofReal_sub, Complex.ofReal_sum, sub_eq_add_neg, ← sum_neg_distrib]
  simp only [Complex.ofReal_mul, neg_mul]

theorem rate_self {i : ℕ} (hi : i ≤ n) : IsSelfAdjoint (rateOp d0 n s hi) := shown_self _ _ _

theorem light_self : IsSelfAdjoint (lightOp d0 n m s) := shown_self _ _ _

theorem cost_light : shown (tuned d0 n) s _ (rings_force (n := n) d0 m).calm = (-1 : ℂ) • lightOp d0 n m s := by
  rw [lightOp, shown, shown]
  have k := seen_scale ((light_calm d0 n m).mild (tuned d0 n) s) (-1) (by
    have := ((rings_force (n := n) d0 m).calm).mild (tuned d0 n) s
    convert this using 2
    rw [cost]; push_cast; ring)
  rw [← k]
  congr 1
  funext z
  rw [cost]; push_cast; ring

theorem sea_goes (x : State (Fin n)) (t : ℝ) : HasDerivAt (fun t => (sea d0 n m s).go t x) (-Complex.I • (-((s ^ 2 : ℝ) : ℂ) • lightOp d0 n m s ((sea d0 n m s).go t x))) t := by
  have q : ∀ y, (((s ^ 2 : ℝ) : ℂ) • shown (tuned d0 n) s _ (rings_force (n := n) d0 m).calm) y = -((s ^ 2 : ℝ) : ℂ) • lightOp d0 n m s y := fun y => by
    simp only [cost_light, ContinuousLinearMap.smul_apply, neg_smul, one_smul, smul_neg]
  exact (driven_moves (((s ^ 2 : ℝ) : ℂ) • shown (tuned d0 n) s _ (rings_force (n := n) d0 m).calm) (scaled (shown_self (tuned d0 n) s _) _) x t).congr_deriv (congrArg (-Complex.I • ·) (q _))

/-- The energy of the waves is the opposite of the speed of light at the mirror, times the square of the scale. -/
theorem sea_moves (x : State (Fin n)) : HasDerivAt (fun t => (sea d0 n m s).go t x) (-Complex.I • (-((s ^ 2 : ℝ) : ℂ) • lightOp d0 n m s x)) 0 := by
  have h := sea_goes d0 n m s x 0
  rwa [(sea d0 n m s).zero] at h

/-- The speed of light at the mirror does not change along the motion. -/
theorem light_along (x : State (Fin n)) (t : ℝ) : lightOp d0 n m s ((sea d0 n m s).go t x) = (sea d0 n m s).go t (lightOp d0 n m s x) := by
  have h := driven_one (((s ^ 2 : ℝ) : ℂ) • shown (tuned d0 n) s _ (rings_force (n := n) d0 m).calm) (scaled (shown_self (tuned d0 n) s _) _) (y := fun t => lightOp d0 n m s ((sea d0 n m s).go t x)) (fun t => by
    have a := ((lightOp d0 n m s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (sea_goes d0 n m s x t)
    refine a.congr_deriv ?_
    show lightOp d0 n m s (-Complex.I • (-((s ^ 2 : ℝ) : ℂ) • lightOp d0 n m s ((sea d0 n m s).go t x))) = _
    simp only [cost_light, ContinuousLinearMap.smul_apply, map_smul, neg_smul, one_smul, smul_neg, map_neg]) t
  refine h.trans ?_
  show (sea d0 n m s).go t (lightOp d0 n m s ((sea d0 n m s).go 0 x)) = _
  rw [(sea d0 n m s).zero]

variable {d0 n m s}

theorem rate_le {R ρ E : ℝ} (h : Laid R ρ E d n m) {i : ℕ} (hi : i ≤ n) (far : ρ ≤ (i + 1 / 2) * d) : ‖rateOp d0 n s hi‖ ≤ Real.exp (R / ρ) := by
  refine seen_le _ (Real.exp_pos _).le fun z => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (slow_pos _ _ _)]
  exact Real.exp_le_exp.mpr (slow_le h (ext_out _ le_rfl) hi far)

theorem light_le {R ρ E : ℝ} (h : Laid R ρ E d n m) : ‖lightOp d0 n m s‖ ≤ 1 + R * E * Real.exp (R / ρ) := by
  have := h.wide
  have := h.bound
  refine seen_le _ (by positivity) fun z => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact speed_le h (ext_out _ le_rfl) (Nat.le_succ n)
end theory

section follow
variable {R ρ E d : ℝ} {n : ℕ} {m : ℕ → ℝ} (h : Laid R ρ E d n m) {M : ℝ}
include h

/-- The stability of the rings, in the form that the quantum theory needs. -/
theorem steady {ψ₀ p₀ : Fin n → ℝ} (e : Even M d n (ext ψ₀) (ext p₀)) {v₀ u₀ : ℕ → ℝ} (vn : v₀ n = 0) {θ : ℝ} (θ0 : 0 ≤ θ) (r1 : ∀ j, j < n → |v₀ j - rise d n m (ext ψ₀) (ext p₀) j| ≤ θ) (r2 : ∀ j, j < n → |(v₀ (j + 1) - rise d n m (ext ψ₀) (ext p₀) (j + 1)) - (v₀ j - rise d n m (ext ψ₀) (ext p₀) j)| ≤ θ * d)
    (r3 : ∀ j, j < n → |wt d j * u₀ j - push d n m (ext ψ₀) (ext p₀) j| ≤ θ * d) (ψ p : Fin n → ℝ) :
    2 * (∑ i, ∑ j, form d n i j * (ψ i - ψ₀ i) * (2 * wt d j * rise d n m (ext ψ) (ext p) j / (2 * wt d j) - v₀ j) + ∑ i : Fin n, wt d i * ((p i - p₀ i) * (-(-(2 * push d n m (ext ψ) (ext p) i) / (2 * wt d i)) - u₀ i)))
      ≤ 2 * apartC R ρ E M * gap (fun i : Fin n => wt d i) (form d n) (ψ - ψ₀) (p - p₀) + 2 * (θ ^ 2 * (n + R ^ 2)) := by
  have d0 := h.thin
  have w : ∀ j : ℕ, wt d j ≠ 0 := fun j => (wt_pos d0 j).ne'
  let y : Fin n → ℝ := fun j => rise d n m (ext ψ) (ext p) j - v₀ j
  have ey : ∀ k, k ≤ n → ext y k = rise d n m (ext ψ) (ext p) k - v₀ k := fun k hk => by
    rcases hk.lt_or_eq with l | l
    · rw [ext, dif_pos l]
    · subst l
      rw [ext_out _ le_rfl, vn, rise, ext_out _ le_rfl, mul_zero, sub_zero]
  have a : ∑ i, ∑ j, form d n i j * (ψ i - ψ₀ i) * (2 * wt d j * rise d n m (ext ψ) (ext p) j / (2 * wt d j) - v₀ j) = ∑ k ∈ range n, (((k : ℝ) + 1) * step (ψ - ψ₀) k * step y k + wt d k * ext (ψ - ψ₀) k * ext y k) := by
    rw [← form_pair]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero (w j))]
    rfl
  have b : ∑ i : Fin n, wt d i * ((p i - p₀ i) * (-(-(2 * push d n m (ext ψ) (ext p) i) / (2 * wt d i)) - u₀ i)) = ∑ k ∈ range n, (ext p k - ext p₀ k) * (push d n m (ext ψ) (ext p) k - wt d k * u₀ k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (ext p k - ext p₀ k) * (push d n m (ext ψ) (ext p) k - wt d k * u₀ k))]
    refine sum_congr rfl fun i _ => ?_
    rw [ext_in, ext_in]
    have := w i
    field_simp
  have g : gap (fun i : Fin n => wt d i) (form d n) (ψ - ψ₀) (p - p₀) = norm2 d n (fun j => ext ψ j - ext ψ₀ j) (fun j => ext p j - ext p₀ j) := by
    rw [form_gap]
    exact congrArg₂ _ (funext fun j => ext_sub _ _ _) (funext fun j => ext_sub _ _ _)
  have t := sturdy h e (ext_out ψ le_rfl) (ext_out p le_rfl) θ0 r1 r2 r3
  rw [a, b, ← sum_add_distrib, g]
  have q : ∑ k ∈ range n, (((k : ℝ) + 1) * step (ψ - ψ₀) k * step y k + wt d k * ext (ψ - ψ₀) k * ext y k + (ext p k - ext p₀ k) * (push d n m (ext ψ) (ext p) k - wt d k * u₀ k)) = ∑ j ∈ range n, (((j : ℝ) + 1) * ((ext ψ (j + 1) - ext ψ₀ (j + 1)) - (ext ψ j - ext ψ₀ j)) * ((rise d n m (ext ψ) (ext p) (j + 1) - v₀ (j + 1)) - (rise d n m (ext ψ) (ext p) j - v₀ j)) + wt d j * (ext ψ j - ext ψ₀ j) * (rise d n m (ext ψ) (ext p) j - v₀ j) + (ext p j - ext p₀ j) * (push d n m (ext ψ) (ext p) j - wt d j * u₀ j)) := by
    refine sum_congr rfl fun k hk => ?_
    have kn := mem_range.mp hk
    rw [step, step, ext_sub, ext_sub, ey k kn.le, ey (k + 1) kn]
  rw [q]
  linarith

/-- The rate of a clock and the speed of light are near to those of the smooth motion, if the waves are near to it. -/
theorem close {ψ₀ p₀ : Fin n → ℝ} (e : Even M d n (ext ψ₀) (ext p₀)) (ψ p : Fin n → ℝ) :
    (∀ i, i ≤ n → ρ ≤ (i + 1 / 2) * d → (slow d n (ext ψ) (ext p) i - slow d n (ext ψ₀) (ext p₀) i) ^ 2 ≤ rateC R ρ M ^ 2 * gap (fun i : Fin n => wt d i) (form d n) (ψ - ψ₀) (p - p₀)) ∧
      (speed d n m (ext ψ) (ext p) n - speed d n m (ext ψ₀) (ext p₀) n) ^ 2 ≤ lightC R ρ E M ^ 2 * gap (fun i : Fin n => wt d i) (form d n) (ψ - ψ₀) (p - p₀) := by
  have g : gap (fun i : Fin n => wt d i) (form d n) (ψ - ψ₀) (p - p₀) = norm2 d n (fun j => ext ψ j - ext ψ₀ j) (fun j => ext p j - ext p₀ j) := by
    rw [form_gap]
    exact congrArg₂ _ (funext fun j => ext_sub _ _ _) (funext fun j => ext_sub _ _ _)
  have d0 := h.thin
  have g0 : 0 ≤ norm2 d n (fun j => ext ψ j - ext ψ₀ j) (fun j => ext p j - ext p₀ j) := sum_nonneg fun j _ => by
    have := (wt_pos d0 j).le
    positivity
  set N := norm2 d n (fun j => ext ψ j - ext ψ₀ j) (fun j => ext p j - ext p₀ j)
  have S0 := Real.sqrt_nonneg N
  have hS : N ≤ √N ^ 2 := (Real.sq_sqrt g0).ge
  rw [g]
  constructor
  · intro i hi far
    have k := slow_near h e (ext_out ψ le_rfl) S0 hS hi far
    have := sq_le_sq' (by linarith [(abs_le.mp k).1]) (abs_le.mp k).2
    rwa [mul_pow, Real.sq_sqrt g0] at this
  · have k := speed_near h e (ext_out ψ le_rfl) S0 hS (Nat.le_succ n)
    have := sq_le_sq' (by linarith [(abs_le.mp k).1]) (abs_le.mp k).2
    rwa [mul_pow, Real.sq_sqrt g0] at this
end follow

#print axioms ext_sum
#print axioms ext_sub
#print axioms step_sum
#print axioms form_pair
#print axioms form_gap
#print axioms keys
#print axioms times_add
#print axioms seen_add
#print axioms mild_sum
#print axioms seen_sum
#print axioms seen_split
#print axioms light_calm
#print axioms axis_calm
#print axioms light_parts
#print axioms rate_self
#print axioms light_self
#print axioms cost_light
#print axioms sea_goes
#print axioms sea_moves
#print axioms light_along
#print axioms rate_le
#print axioms light_le
#print axioms steady
#print axioms close
end Ringed
