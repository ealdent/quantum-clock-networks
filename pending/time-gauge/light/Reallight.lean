import Wavesum
import Dipoles
import Lighttime
import Boxlaw

/- **The bounds of `Litbody.Lit` hold for true light.** `Φ` is a solution of the equation without time for matter and light, with the true strength of light, in which every power of the number of quanta has a finite mean. The matter couples to the wave `k` by `r k` times one quantity `d` of the matter. The frequencies lie between `γ` and `top`, and two of them differ by at least `γ`. Then the number `S`, which bounds the strengths of the waves in `Φ`, gives all bounds that are needed: for the mean square of the field, for the field added up over any time, and for how fast the field changes (`real_lit`). -/
namespace Reallight
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open OneTime (turn turn_norm)
open Portrait (area)
open Askall (amp amp_flows)
open Asklight (push seen rest seen_sum left_adds adds_up sent acts)
open Lightclock (Timeless turned light_course)
open Lighttime (turned_both)
open Pairsums Lightforce Wavesum
open Courses Meanbound Bodycourse Drifting Litbody Dipoles

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : κ → W →L[ℂ] W} {E : ℝ} {Φ : (κ →₀ ℕ) → W}

/-- The state of the matter that is found is measurable in the amplitudes of the light. -/
theorem seen_meas (hΦ : Summable fun n => ‖Φ n‖ ^ 2) : StronglyMeasurable (seen Φ) :=
  stronglyMeasurable_of_tendsto atTop (fun t : Finset (κ →₀ ℕ) => Finset.stronglyMeasurable_sum t fun n _ => ((amp_flows n).smul continuous_const).stronglyMeasurable) (tendsto_pi_nhds.mpr fun z => by
    simp only [Finset.sum_apply]
    exact seen_sum hΦ z)

variable [DecidableEq κ]

omit [DecidableEq κ] in
/-- The rest is measurable in the amplitudes of the light. -/
theorem rest_meas (A : κ → W →L[ℂ] W) (hΦ : Summable fun n => ‖Φ n‖ ^ 2) : StronglyMeasurable (rest A Φ) := by
  have each : ∀ k, StronglyMeasurable fun z => ∑' n, Askall.left k n z • adjoint (A k) (Φ n) := fun k =>
    stronglyMeasurable_of_tendsto atTop (fun t : Finset (κ →₀ ℕ) => Finset.stronglyMeasurable_sum t fun n _ => (show Continuous fun z => Askall.left k n z • adjoint (A k) (Φ n) by
      have a := amp_flows (κ := κ)
      unfold Askall.left Askall.down
      exact ((continuous_const.mul (a _)).sub ((continuous_apply k).mul (a _))).smul continuous_const).stronglyMeasurable) (tendsto_pi_nhds.mpr fun z => by
      simp only [Finset.sum_apply]
      exact (adds_up (left_adds k z) (sent (adjoint (A k)) hΦ)).hasSum)
  have e : rest A Φ = ∑ k, fun z => ∑' n, Askall.left k n z • adjoint (A k) (Φ n) := funext fun z => by rw [Finset.sum_apply, rest]
  rw [e]
  exact Finset.stronglyMeasurable_sum Finset.univ fun k _ => each k

omit [Fintype κ] [DecidableEq κ] [CompleteSpace W] in
/-- The law of the matter, read forwards. -/
theorem forward (group : ∀ s t w, R (s + t) w = R s (R t w)) {h : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) : Law R h := fun v t => by
  have zero : ∀ w, R 0 w = w := fun w => (R 0).injective (by rw [← group, add_zero])
  have back : ∀ s w, (R s).symm w = R (-s) w := fun s w => (R s).injective (by rw [LinearIsometryEquiv.apply_symm_apply, ← group, add_neg_cancel, zero])
  have d := hh (R t v) 0
  have s0 : (R 0).symm (h (R t v)) = h (R t v) := by rw [back, neg_zero, zero]
  rw [s0] at d
  have e : (fun s => R s v) = fun s => (R (-(s - t))).symm (R t v) := funext fun s => by
    rw [back, neg_neg, ← group, sub_add_cancel]
  rw [e]
  have d' : HasDerivAt (fun s => (R s).symm (R t v)) (Complex.I • h (R t v)) (-(t - t)) := by rwa [sub_self, neg_zero]
  have i : HasDerivAt (fun s => -(s - t)) (-1 : ℝ) t := ((hasDerivAt_id t).sub_const t).neg
  exact (d'.scomp t i).congr_deriv ((neg_one_smul ℝ _).trans (neg_smul _ _).symm)

omit [Fintype κ] [DecidableEq κ] in
/-- A turn by a small angle does little. -/
theorem turn_near (θ : ℝ) : ‖turn θ - 1‖ ≤ |θ| := by
  have d : ∀ r ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun r : ℝ => turn (1 * r)) (Complex.I * (1 : ℝ) * turn (1 * r)) Set.univ r := fun r _ => (Anyroom.turn_moves 1 r).hasDerivWithinAt
  have n := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) d (fun r _ => by rw [norm_mul, norm_mul, turn_norm]; simp) (Set.mem_univ 0) (Set.mem_univ θ)
  have z : turn 0 = 1 := by simp [turn]
  simp only [one_mul, sub_zero, z, Real.norm_eq_abs] at n
  exact n

/-- The numbers of the waves for the field at the time `u`. -/
noncomputable def atTime (f : κ → ℝ) (r : κ → ℝ) (u : ℝ) : κ → ℂ := fun k => r k * turn (-f k * u)

/-- The numbers of the waves for the field added up over the time. -/
noncomputable def addedUp (f : κ → ℝ) (r : κ → ℝ) (u : ℝ) : κ → ℂ := fun k => r k * (Complex.I / f k) * turn (-f k * u)

omit [DecidableEq κ] in
theorem field_at (r : κ → ℝ) (u : ℝ) (z : κ → ℂ) : field r (turned f u z) = 2 * (swell (atTime f r u) z).re := by
  unfold field felt swell atTime turned
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

omit [DecidableEq κ] in
/-- The field is the rate at which its sum grows. -/
theorem field_adds (pos : ∀ k, 0 < f k) (r : κ → ℝ) (z : κ → ℂ) (u : ℝ) : HasDerivAt (fun u => 2 * (swell (addedUp f r u) z).re) (field r (turned f u z)) u := by
  rw [field_at]
  have each : ∀ k, HasDerivAt (fun u => addedUp f r u k * z k) (atTime f r u k * z k) u := fun k => by
    have t : HasDerivAt (fun u : ℝ => turn (-f k * u)) (turn (-f k * u) * ((-f k : ℝ) * Complex.I)) u := by
      have a : HasDerivAt (fun u : ℝ => ((-f k * u : ℝ) : ℂ) * Complex.I) (((-f k : ℝ) : ℂ) * Complex.I) u := by
        have b : HasDerivAt (fun u : ℝ => -f k * u) (-f k) u := by simpa using (hasDerivAt_id u).const_mul (-f k)
        exact b.ofReal_comp.mul_const _
      exact a.cexp
    refine ((t.const_mul (r k * (Complex.I / f k))).mul_const (z k)).congr_deriv ?_
    have n : (f k : ℂ) ≠ 0 := by exact_mod_cast (pos k).ne'
    unfold atTime
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  have s := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => each k
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u s).const_mul 2

omit [DecidableEq κ] in
theorem swell_sub (c c' z : κ → ℂ) : swell c z - swell c' z = swell (fun k => c k - c' k) z := by
  unfold swell
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [DecidableEq κ] in
theorem swell_flows (c : κ → ℂ) : Continuous (swell c) := by
  unfold swell
  fun_prop

/-- The strength of the waves in the state `Φ` for a body with the couplings `r k`. -/
noncomputable def strength (γ : ℝ) (r : κ → ℝ) (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) : ℝ := ∑ k, r k ^ 2 * (quanta Φ k + 1) + 2 / γ * (∑ k, |r k| * ‖A k‖) * ∑ k, |r k| * √(quanta Φ k)

/-- **One bound for all sums over the waves.** -/
theorem waves_atmost (tame : Tame Φ) (one : len Φ = 1) (h : Timeless f R A E Φ) {γ : ℝ} (γ0 : 0 < γ) (gaps : ∀ k l, k ≠ l → γ ≤ |f k - f l|) {r : κ → ℝ} {S : ℝ} (hS : strength γ r A Φ ≤ S) {c : κ → ℂ} {b : ℝ} (b0 : 0 ≤ b) (le : ∀ k, ‖c k‖ ≤ b * |r k|) :
    Atmost (area κ) (fun z => (2 * (swell c z).re) ^ 2 * ‖seen Φ z‖ ^ 2) (4 * (b ^ 2 * S)) := by
  obtain ⟨i, s⟩ := swell_under tame one h γ0 gaps b0 le
  have s' := s.trans (mul_le_mul_of_nonneg_left hS (sq_nonneg b))
  refine ((atmost_of_integral i (fun _ => by positivity) s').const_mul (by norm_num : (0 : ℝ) ≤ 4)).mono fun z => ?_
  have a := Complex.abs_re_le_norm (swell c z)
  have q : (swell c z).re ^ 2 ≤ ‖swell c z‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
  have := mul_le_mul_of_nonneg_right q (sq_nonneg ‖seen Φ z‖)
  nlinarith

omit [DecidableEq κ] in
/-- **The force on the matter** is the field times the quantity `d`. -/
theorem push_field {d : W →L[ℂ] W} (sym : adjoint d = d) (r : κ → ℝ) (z : κ → ℂ) : push (fun k => (r k : ℂ) • d) z = field r z • d := by
  have c : ((field r z : ℝ) : ℂ) = conj (felt r z) + felt r z := by
    rw [add_comm, Complex.add_conj, field]
  rw [← Complex.coe_smul, push, c, felt, map_sum, ← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

/-- **True light has all the bounds.** -/
theorem real_lit {r : κ → ℝ} {d h : W →L[ℂ] W} (tame : Tame Φ) (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (true_ : Timeless f R (fun k => (r k : ℂ) • d) E Φ) (law : Law R h) (self : adjoint h = h) (sym : adjoint d = d)
    {γ top S g T s : ℝ} (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (high : ∀ k, f k ≤ top) (gaps : ∀ k l, k ≠ l → γ ≤ |f k - f l|) (top0 : 0 ≤ top) (S0 : 0 ≤ S) (hS : strength γ r (fun k => (r k : ℂ) • d) Φ ≤ S)
    (g0 : 0 ≤ g) (hg : ∑ k, ‖(r k : ℂ) • d‖ ^ 2 ≤ g ^ 2) (s0 : 0 < s) (sT : s ≤ T) :
    Lit (area κ) (turned f) R (push fun k => (r k : ℂ) • d) (seen Φ) (rest (fun k => (r k : ℂ) • d) Φ) E g h (Submodule.span ℝ (Set.range fun _ : Unit => d)) (fun z => √(∑ _ : Unit, field r z ^ 2)) (reach fun _ : Unit => d) (2 * √S) (reach (fun _ : Unit => d) * (4 / γ * √S)) (reach (fun _ : Unit => d) * (2 * top * √S)) T s := by
  have len1 : len Φ = 1 := by rw [len, one.tsum_eq, Real.sqrt_one]
  have pos : ∀ k, 0 < f k := fun k => γ0.trans_le (low k)
  have sq := Real.sq_sqrt S0
  have unit : ∀ θ, ‖turn θ‖ = 1 := fun θ => turn_norm θ
  have F : (push fun k => (r k : ℂ) • d) = fun z => ∑ c : Unit, (fun _ : Unit => field r) c z • (fun _ : Unit => d) c := funext fun z => by
    rw [push_field sym, Fintype.sum_unique]
  have course := light_course one true_ hg
  rw [F] at course ⊢
  have fm : Continuous (field r) := by unfold field felt; fun_prop
  refine lit_of_parts (e := fun _ => field r) (a := fun _ u z => 2 * (swell (addedUp f r u) z).re) course law self (turned_both f).measurable (seen_meas one.summable) (rest_meas _ one.summable) (fun _ => fm.measurable) g0 (by positivity) (by positivity) (by positivity) s0 sT ?_ (fun _ z u => field_adds pos r z u) (fun _ => ?_) ?_ ?_
  · intro u _ _
    simp only [Fintype.sum_unique, field_at]
    refine (waves_atmost tame len1 true_ γ0 gaps hS zero_le_one fun k => ?_).weaken (le_of_eq ?_)
    · rw [atTime, norm_mul, unit, Complex.norm_real, Real.norm_eq_abs, mul_one, one_mul]
    · rw [mul_pow, sq]; ring
  · exact (((Complex.continuous_re.comp (swell_flows _)).const_smul (2 : ℝ)).sub ((Complex.continuous_re.comp (swell_flows _)).const_smul (2 : ℝ))).measurable
  · simp only [Fintype.sum_unique, ← mul_sub, ← Complex.sub_re, swell_sub]
    refine (waves_atmost tame len1 true_ γ0 gaps hS (b := 2 / γ) (by positivity) fun k => ?_).weaken (le_of_eq ?_)
    · have e : addedUp f r T k - addedUp f r 0 k = r k * (Complex.I / f k) * (turn (-f k * T) - turn (-f k * 0)) := by unfold addedUp; ring
      have t2 : ‖turn (-f k * T) - turn (-f k * 0)‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [unit, unit]; norm_num)
      have inv : 1 / f k ≤ 1 / γ := one_div_le_one_div_of_le γ0 (low k)
      rw [e, norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (pos k).le]
      have k1 := mul_le_mul inv t2 (norm_nonneg _) (by positivity)
      have k2 := mul_le_mul_of_nonneg_left k1 (abs_nonneg (r k))
      refine le_trans (le_of_eq (by ring)) (k2.trans_eq (by ring))
    · rw [mul_pow (4 / γ), sq]; ring
  · intro u u0 _
    simp only [Fintype.sum_unique]
    have e : ∀ z, field r (turned f u z) - field r z = 2 * (swell (fun k => atTime f r u k - atTime f r 0 k) z).re := fun z => by
      have z0 : field r z = field r (turned f 0 z) := by rw [Lightclock.turned_zero]
      rw [z0, field_at, field_at, ← mul_sub, ← Complex.sub_re, swell_sub]
    simp only [e]
    refine (waves_atmost tame len1 true_ γ0 gaps hS (b := top * u) (by positivity) fun k => ?_).weaken (le_of_eq ?_)
    · have e : atTime f r u k - atTime f r 0 k = r k * (turn (-f k * u) - 1) := by
        have : turn (-f k * 0) = 1 := by simp [turn]
        unfold atTime
        rw [this]
        ring
      have t := turn_near (-f k * u)
      rw [abs_mul, abs_neg, abs_of_pos (pos k), abs_of_nonneg u0] at t
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (t.trans (mul_le_mul_of_nonneg_right (high k) u0)) (abs_nonneg _)
    · rw [mul_pow, mul_pow, mul_pow, sq]; ring

#print axioms seen_meas
#print axioms rest_meas
#print axioms forward
#print axioms turn_near
#print axioms field_at
#print axioms field_adds
#print axioms swell_sub
#print axioms swell_flows
#print axioms waves_atmost
#print axioms push_field
#print axioms real_lit
end Reallight
