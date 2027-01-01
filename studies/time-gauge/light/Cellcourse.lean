import Cutpoints
import Coursetime
import Lawstands

/- **Along the marks of all waves the matter follows Schrödinger's equation, in every state with one exact energy.** The waves have the frequencies `q k * f₀` with whole numbers `q k`. If all waves go on for the time `π / (J f₀)`, the mark `b k` of the wave `k` becomes the mark `b k + q k`. One wave, `k₀`, is the slowest: `q k₀ = 1`. A history begins at marks `β` with `β k₀ = 0`, and it takes `2 J` steps until the slowest wave is back. In this time the wave `k` makes `q k` rounds. `histories` says: for each cell and each beginning there is one solution of Schrödinger's equation in the classical waves, and the states of the matter at the marks are its moments. The squares of all errors together are at most `(2 π / f₀) ^ 2` times the sum of the rests in `Goodcuts.strays`. Each square counts with the true chance of the answer. -/
namespace Cellcourse
open MeasureTheory ContinuousLinearMap Cells Cellrest Goodcuts
open OneTime (turn turn_norm turn_add)
open Wavedial (turn_conj turn_zero)
open Waveclocks (energy)
open Asklight (acts)
open scoped ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The angles after the time `t`. -/
def go (f x : κ → ℝ) (t : ℝ) (k : κ) : ℝ := x k + f k * t

omit [CompleteSpace W] in
theorem view_cont (J : ℕ) (c : κ → ℕ) (Φ : (κ →₀ ℕ) → W) (f x : κ → ℝ) : Continuous fun t => view J c Φ (go f x t) := by
  unfold view turn phase go
  fun_prop

omit [DecidableEq κ] in
theorem force_cont (c : κ → ℕ) (A : κ → W →L[ℂ] W) (f x : κ → ℝ) : Continuous fun t => force c A (go f x t) := by
  unfold force turn go
  fun_prop

theorem rest_cont (J : ℕ) (c : κ → ℕ) (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) (f x : κ → ℝ) : Continuous fun t => rest J c A Φ (go f x t) :=
  (view_cont J c _ f x).sub ((force_cont c A f x).clm_apply (view_cont J c Φ f x))

omit [DecidableEq κ] in
theorem force_self (c : κ → ℕ) (A : κ → W →L[ℂ] W) (θ : κ → ℝ) : adjoint (force c A θ) = force c A θ := by
  unfold force
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearIsometryEquiv.map_smulₛₗ, map_add, LinearIsometryEquiv.map_smulₛₗ, LinearIsometryEquiv.map_smulₛₗ, adjoint_adjoint, Complex.conj_ofReal, turn_conj, turn_conj, neg_neg, add_comm]

/-- **Schrödinger's equation on a cell**, with the rest. This is exact. -/
theorem view_moves {f : κ → ℝ} {E : ℝ} {h : W →L[ℂ] W} {A : κ → W →L[ℂ] W} {Φ : (κ →₀ ℕ) → W} (plain : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) (J : ℕ) (c : κ → ℕ) (x : κ → ℝ) (t : ℝ) :
    HasDerivAt (fun t => turn (-E * t) • view J c Φ (go f x t)) (-Complex.I • ((h + force c A (go f x t)) (turn (-E * t) • view J c Φ (go f x t)) + turn (-E * t) • rest J c A Φ (go f x t))) t := by
  have en : ∀ n : κ →₀ ℕ, energy f n = ∑ k, n k * f k := fun n => Finsupp.sum_fintype _ _ fun _ => by simp
  have ph : ∀ (n : κ →₀ ℕ) t, phase n (go f x t) = phase n x + energy f n * t := fun n t => by
    rw [en, phase, phase, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [go]; ring
  have tm : ∀ a b t : ℝ, HasDerivAt (fun t => turn (b + a * t)) ((a * Complex.I : ℂ) * turn (b + a * t)) t := fun a b t => by
    have k := ((((hasDerivAt_id t).const_mul a).const_add b |>.ofReal_comp).mul_const Complex.I).cexp
    refine k.congr_deriv ?_
    simp only [turn, id, mul_one]
    ring
  have shape : ∀ (v : (κ →₀ ℕ) → W) t, turn (-E * t) • view J c v (go f x t) = ∑ n ∈ box J c, turn (phase n x + (energy f n - E) * t) • v n := fun v t => by
    rw [view, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_smul, ← turn_add, ph]
    congr 2
    ring
  have d : HasDerivAt (fun t => ∑ n ∈ box J c, turn (phase n x + (energy f n - E) * t) • Φ n) (∑ n ∈ box J c, (((energy f n - E : ℝ) * Complex.I : ℂ) * turn (phase n x + (energy f n - E) * t)) • Φ n) t := HasDerivAt.fun_sum fun n _ => (tm (energy f n - E) (phase n x) t).smul_const (Φ n)
  rw [← funext (shape Φ)] at d
  refine d.congr_deriv ?_
  have whole : (h + force c A (go f x t)) (turn (-E * t) • view J c Φ (go f x t)) + turn (-E * t) • rest J c A Φ (go f x t) = h (turn (-E * t) • view J c Φ (go f x t)) + turn (-E * t) • view J c (acts A Φ) (go f x t) := by
    rw [ContinuousLinearMap.add_apply, map_smul (force c A (go f x t)), rest, smul_sub]
    abel
  rw [whole, shape, shape, map_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← plain n, map_smul]
  push_cast
  module

/-- The matter in the classical waves of the cell `c`, which begin at the angles `x`. -/
def Moves (h : W →L[ℂ] W) (A : κ → W →L[ℂ] W) (f : κ → ℝ) (c : κ → ℕ) (x : κ → ℝ) (ψ : ℝ → W) : Prop := ∀ t, HasDerivAt ψ (-Complex.I • (h + force c A (go f x t)) (ψ t)) t

/-- **One history** on one cell, from one beginning. -/
theorem one_history {f : κ → ℝ} {E : ℝ} {h : W →L[ℂ] W} (self : adjoint h = h) {A : κ → W →L[ℂ] W} {Φ : (κ →₀ ℕ) → W} (plain : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) (J : ℕ) (c : κ → ℕ) (x : κ → ℝ) :
    ∃ ψ : ℝ → W, ψ 0 = view J c Φ x ∧ (∀ t, ‖ψ t‖ = ‖ψ 0‖) ∧ Moves h A f c x ψ ∧ ∀ t, 0 ≤ t → ‖turn (-E * t) • view J c Φ (go f x t) - ψ t‖ ≤ ∫ s in (0 : ℝ)..t, ‖rest J c A Φ (go f x s)‖ := by
  obtain ⟨M, hM⟩ := Lawstands.exists_law (U₀ := fun _ => LinearIsometryEquiv.refl ℂ W) (K := fun t => h + force c A (go f x t)) (fun _ => continuous_const) (fun t => by rw [map_add, self, force_self]) fun v => ((continuous_const.add (force_cont c A f x)).clm_apply continuous_const)
  have zero : go f x 0 = x := funext fun k => by rw [go, mul_zero, add_zero]
  refine ⟨fun t => M t (view J c Φ x), hM.start _, fun t => by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map], fun t => hM.moves _ t, fun t t0 => ?_⟩
  have rc := rest_cont J c A Φ f x
  have tc : Continuous fun s => turn (-E * s) • rest J c A Φ (go f x s) := (Lawstands.turn_cont (-E)).smul rc
  have k := Coursetime.slip hM (fun _ => rfl) (y := fun t => turn (-E * t) • view J c Φ (go f x t)) (ρ := fun t => turn (-E * t) • rest J c A Φ (go f x t)) (fun t => view_moves plain J c x t) t0 (tc.norm.intervalIntegrable _ _)
  simp only [mul_zero, turn_zero, one_smul, zero, norm_smul, turn_norm, one_mul] at k
  exact k

/-- The square of a mean is at most the mean of the squares. -/
theorem mean_sq {g : ℝ → ℝ} (gc : Continuous g) {P : ℝ} (P0 : 0 < P) : (∫ s in (0 : ℝ)..P, g s) ^ 2 ≤ P * ∫ s in (0 : ℝ)..P, g s ^ 2 := by
  set m := ∫ s in (0 : ℝ)..P, g s with hm
  have a : 0 ≤ ∫ s in (0 : ℝ)..P, (g s - m / P) ^ 2 := intervalIntegral.integral_nonneg P0.le fun _ _ => sq_nonneg _
  have e : ∫ s in (0 : ℝ)..P, (g s - m / P) ^ 2 = (∫ s in (0 : ℝ)..P, g s ^ 2) - m ^ 2 / P := by
    have i1 : IntervalIntegrable (fun s => g s ^ 2) volume 0 P := (gc.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => 2 * (m / P) * g s) volume 0 P := (continuous_const.mul gc).intervalIntegrable _ _
    have s : ∀ s, (g s - m / P) ^ 2 = (g s ^ 2 - 2 * (m / P) * g s) + (m / P) ^ 2 := fun s => by ring
    simp only [s]
    rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hm]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e, sub_nonneg, div_le_iff₀ P0] at a
  linarith

/-- Where the histories begin: the slowest wave shows the mark `0`. -/
def firsts (κ : Type*) [Fintype κ] [DecidableEq κ] (k₀ : κ) (J : ℕ) : Finset (κ → ℕ) := (dials κ J).filter fun β => β k₀ = 0

/-- The marks after `j` steps. -/
def step (q β : κ → ℕ) (j : ℕ) (k : κ) : ℕ := β k + j * q k

/-- The rest does not see whole rounds of the dials. -/
theorem rest_back {J : ℕ} (J0 : J ≠ 0) (c : κ → ℕ) (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) {b b' : κ → ℕ} (same : ∀ k, b k % (2 * J) = b' k % (2 * J)) (x : κ → ℝ) : rest J c A Φ (fun k => angle J b k + x k) = rest J c A Φ fun k => angle J b' k + x k := by
  have v : ∀ u : (κ →₀ ℕ) → W, view J c u (fun k => angle J b k + x k) = view J c u fun k => angle J b' k + x k := fun u =>
    Finset.sum_congr rfl fun n _ => by rw [back J0 n same]
  have t : ∀ k, turn (angle J b k + x k) = turn (angle J b' k + x k) := fun k => by
    have e : ∀ θ : κ → ℝ, phase (Finsupp.single k 1) θ = θ k := fun θ => by
      have := phase_add (0 : κ →₀ ℕ) k 1 θ
      rw [zero_add] at this
      rw [this, phase]
      simp
    have := back J0 (Finsupp.single k 1) same x
    rwa [e, e] at this
  have t' : ∀ k, turn (-(angle J b k + x k)) = turn (-(angle J b' k + x k)) := fun k => by rw [← turn_conj, ← turn_conj, t]
  rw [rest, rest, v, v, force, force]
  simp only [t, t']

/-- Each mark of all waves belongs to at most one history and one step. -/
theorem steps_once {J : ℕ} {q : κ → ℕ} {k₀ : κ} (slow : q k₀ = 1) {F : (κ → ℕ) → ℝ} (F0 : ∀ b, 0 ≤ F b) (round : ∀ b b' : κ → ℕ, (∀ k, b k % (2 * J) = b' k % (2 * J)) → F b = F b') : ∑ β ∈ firsts κ k₀ J, ∑ j ∈ Finset.range (2 * J), F (step q β j) ≤ ∑ b ∈ dials κ J, F b := by
  rw [← Finset.sum_product' (firsts κ k₀ J) (Finset.range (2 * J)) fun β j => F (step q β j)]
  set g : (κ → ℕ) × ℕ → κ → ℕ := fun p k => step q p.1 p.2 k % (2 * J) with hg
  have e : ∀ p ∈ firsts κ k₀ J ×ˢ Finset.range (2 * J), F (step q p.1 p.2) = F (g p) := fun p _ => round _ _ fun k => (Nat.mod_mod _ _).symm
  have inj : Set.InjOn g (firsts κ k₀ J ×ˢ Finset.range (2 * J) : Finset _) := fun p hp p' hp' same => by
    obtain ⟨a, b⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨a', b'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp')
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp a
    obtain ⟨a1', a2'⟩ := Finset.mem_filter.mp a'
    have b := Finset.mem_range.mp b
    have b' := Finset.mem_range.mp b'
    have j : p.2 = p'.2 := by
      have := congrFun same k₀
      simp only [hg, step, slow, a2, a2', mul_one, zero_add] at this
      rwa [Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt b'] at this
    refine Prod.ext (funext fun k => ?_) j
    have := congrFun same k
    simp only [hg, step, j] at this
    have h : p.1 k ≡ p'.1 k [MOD 2 * J] := Nat.ModEq.add_right_cancel' _ this
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (dials_mem.mp a1 k), Nat.mod_eq_of_lt (dials_mem.mp a1' k)] at h
  rw [Finset.sum_congr rfl e, ← Finset.sum_image (f := F) inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b _ _ => F0 b
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
  have := Finset.mem_range.mp (Finset.mem_product.mp hp).2
  exact dials_mem.mpr fun k => Nat.mod_lt _ (by omega)

/-- **All histories together.** `X` bounds the rests on the cells of the list `C`. For each cell `c` and each beginning `β` there is one solution `ψ c β` of Schrödinger's equation in the classical waves. After `j` steps the waves show the marks `step q β j`, and the matter that is left is `ψ c β` at the time `j π / (J f₀)`. The sum of the squares of all errors is at most `(2 π / f₀) ^ 2 X`. -/
theorem histories {f₀ E X : ℝ} (f0 : 0 < f₀) {q : κ → ℕ} {k₀ : κ} (slow : q k₀ = 1) {h : W →L[ℂ] W} (self : adjoint h = h) {A : κ → W →L[ℂ] W} {Φ : (κ →₀ ℕ) → W} (plain : ∀ n, ((E - energy (fun k => q k * f₀) n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) {J : ℕ} (J0 : J ≠ 0) (C : Finset (κ → ℕ))
    (small : ∀ z : κ → ℂ, (∀ k, ‖z k‖ = 1) → ∑ c ∈ C, ∑ m ∈ box J c, ‖∑ k, (more J c A Φ z k m + less J c A Φ z k m)‖ ^ 2 ≤ X) :
    ∃ ψ : (κ → ℕ) → (κ → ℕ) → ℝ → W, (∀ c β, ψ c β 0 = left J Φ c β ∧ (∀ t, ‖ψ c β t‖ = ‖ψ c β 0‖) ∧ Moves h A (fun k => q k * f₀) c (angle J β) (ψ c β)) ∧
      ∑ c ∈ C, ∑ β ∈ firsts κ k₀ J, ∑ j ∈ Finset.range (2 * J), ‖turn (-E * (j * (Real.pi / (J * f₀)))) • left J Φ c (step q β j) - ψ c β (j * (Real.pi / (J * f₀)))‖ ^ 2 ≤ (2 * Real.pi / f₀) ^ 2 * X := by
  set f : κ → ℝ := fun k => q k * f₀ with hf
  have j0 : (0 : ℝ) < J := by positivity
  set τ := Real.pi / (J * f₀) with hτ
  have τ0 : 0 < τ := by positivity
  set P := 2 * Real.pi / f₀ with hP
  have P0 : 0 < P := by positivity
  have Pτ : 2 * J * τ = P := by rw [hP, hτ]; field_simp
  choose ψ start len sol near using fun c β => one_history self plain J c (angle J β)
  have moved : ∀ (β : κ → ℕ) (j : ℕ) (s : ℝ), go f (angle J β) (s + j * τ) = fun k => angle J (step q β j) k + f k * s := fun β j s => funext fun k => by
    rw [go, angle, angle, step, hf, hτ]
    push_cast
    field_simp
    ring
  set r : (κ → ℕ) → (κ → ℕ) → ℝ → ℝ := fun c b s => ‖rest J c A Φ fun k => angle J b k + f k * s‖ with hr
  have rc : ∀ c b, Continuous (r c b) := fun c b => (rest_cont J c A Φ f (angle J b)).norm
  have each : ∀ c, ∀ β, ∀ j ∈ Finset.range (2 * J), ‖turn (-E * (j * τ)) • view J c Φ (angle J (step q β j)) - ψ c β (j * τ)‖ ^ 2 ≤ P * ∑ i ∈ Finset.range (2 * J), ∫ s in (0 : ℝ)..τ, r c (step q β i) s ^ 2 := fun c β j hj => by
    have jP : j * τ ≤ P := by
      rw [← Pτ]
      refine mul_le_mul_of_nonneg_right ?_ τ0.le
      exact_mod_cast (Finset.mem_range.mp hj).le
    have t0 : 0 ≤ j * τ := by positivity
    have k := near c β (j * τ) t0
    have g := moved β j 0
    simp only [zero_add, mul_zero, add_zero] at g
    rw [g] at k
    have mono : ∫ s in (0 : ℝ)..j * τ, r c β s ≤ ∫ s in (0 : ℝ)..P, r c β s :=
      intervalIntegral.integral_mono_interval le_rfl t0 jP (Filter.Eventually.of_forall fun _ => norm_nonneg _) ((rc c β).intervalIntegrable _ _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (k.trans mono) 2).trans ((mean_sq (rc c β) P0).trans (le_of_eq ?_))
    congr 1
    have ad := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun s => r c β s ^ 2) (a := fun i : ℕ => i * τ) (n := 2 * J) fun i _ => ((rc c β).pow 2).intervalIntegrable _ _
    simp only [Nat.cast_zero, zero_mul] at ad
    rw [show ((2 * J : ℕ) : ℝ) * τ = P by push_cast; exact Pτ] at ad
    rw [← ad]
    refine Finset.sum_congr rfl fun i _ => ?_
    have sh := intervalIntegral.integral_comp_add_right (a := 0) (b := τ) (fun s => r c β s ^ 2) (i * τ)
    rw [show ((i + 1 : ℕ) : ℝ) * τ = τ + i * τ by push_cast; ring, ← zero_add ((i : ℝ) * τ), ← zero_add ((i : ℝ) * τ)]
    simp only [zero_add] at sh ⊢
    rw [← sh]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have m := moved β i s
    show ‖rest J c A Φ (go f (angle J β) (s + i * τ))‖ ^ 2 = _
    rw [m]
  have tog : ∑ c ∈ C, ∑ β ∈ firsts κ k₀ J, ∑ j ∈ Finset.range (2 * J), ‖turn (-E * (j * τ)) • view J c Φ (angle J (step q β j)) - ψ c β (j * τ)‖ ^ 2 ≤ P ^ 2 * ((2 * J) ^ Fintype.card κ * X) := by
    have s1 : ∀ c ∈ C, ∑ β ∈ firsts κ k₀ J, ∑ j ∈ Finset.range (2 * J), ‖turn (-E * (j * τ)) • view J c Φ (angle J (step q β j)) - ψ c β (j * τ)‖ ^ 2 ≤ 2 * J * P * ∑ b ∈ dials κ J, ∫ s in (0 : ℝ)..τ, r c b s ^ 2 := fun c _ => by
      have a := Finset.sum_le_sum fun β (_ : β ∈ firsts κ k₀ J) => Finset.sum_le_sum fun j hj => each c β j hj
      refine a.trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
      push_cast
      refine mul_le_mul_of_nonneg_left (steps_once slow (fun b => intervalIntegral.integral_nonneg τ0.le fun _ _ => sq_nonneg _) fun b b' same => ?_) (by positivity)
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hr]
      rw [rest_back J0 c A Φ same]
    refine (Finset.sum_le_sum s1).trans ?_
    rw [← Finset.mul_sum]
    have i1 : ∀ c b, IntervalIntegrable (fun s => r c b s ^ 2) volume 0 τ := fun c b => ((rc c b).pow 2).intervalIntegrable _ _
    have sw : ∑ c ∈ C, ∑ b ∈ dials κ J, ∫ s in (0 : ℝ)..τ, r c b s ^ 2 = ∫ s in (0 : ℝ)..τ, ∑ c ∈ C, ∑ b ∈ dials κ J, r c b s ^ 2 := by
      rw [intervalIntegral.integral_finset_sum fun c _ => by
        have := IntervalIntegrable.sum (dials κ J) fun b _ => i1 c b
        simpa only [Finset.sum_fn] using this]
      exact Finset.sum_congr rfl fun c _ => (intervalIntegral.integral_finset_sum fun b _ => i1 c b).symm
    have b : ∫ s in (0 : ℝ)..τ, ∑ c ∈ C, ∑ b ∈ dials κ J, r c b s ^ 2 ≤ ∫ _ in (0 : ℝ)..τ, (2 * J) ^ Fintype.card κ * X := by
      refine intervalIntegral.integral_mono_on τ0.le (Continuous.intervalIntegrable (continuous_finset_sum _ fun c _ => continuous_finset_sum _ fun b _ => (rc c b).pow 2) _ _) intervalIntegrable_const fun s _ => ?_
      simp only [hr]
      rw [Finset.sum_congr rfl fun c _ => rest_marks J0 c A Φ fun k => f k * s, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (small _ fun k => turn_norm _) (by positivity)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at b
    rw [sw]
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
    rw [← Pτ]
    ring
  refine ⟨fun c β t => (unit κ J : ℂ) • ψ c β t, fun c β => ⟨?_, fun t => ?_, fun t => ?_⟩, ?_⟩
  · simp only
    rw [start, left_view]
  · simp only
    rw [norm_smul, norm_smul, len]
  · refine ((sol c β t).const_smul (unit κ J : ℂ)).congr_deriv ?_
    rw [map_smul, smul_comm]
  · have e : ∀ c β (j : ℕ), ‖turn (-E * (j * τ)) • left J Φ c (step q β j) - (unit κ J : ℂ) • ψ c β (j * τ)‖ ^ 2 = unit κ J ^ 2 * ‖turn (-E * (j * τ)) • view J c Φ (angle J (step q β j)) - ψ c β (j * τ)‖ ^ 2 := fun c β j => by
      rw [left_view, smul_comm (turn _), ← smul_sub, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [e, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left tog (sq_nonneg _)).trans (le_of_eq ?_)
    have u := unit_sq (κ := κ) J0
    calc unit κ J ^ 2 * (P ^ 2 * ((2 * J) ^ Fintype.card κ * X)) = P ^ 2 * (unit κ J ^ 2 * (2 * J) ^ Fintype.card κ * X) := by ring
      _ = _ := by rw [u, one_mul]

#print axioms view_cont
#print axioms force_cont
#print axioms rest_cont
#print axioms force_self
#print axioms view_moves
#print axioms one_history
#print axioms mean_sq
#print axioms rest_back
#print axioms steps_once
#print axioms histories
end Cellcourse
