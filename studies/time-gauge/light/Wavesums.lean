import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Adjoin.Polynomial

/- **Finite sums of overtones of one wave.** The wave turns with the frequency `f`. `Sums f` contains all functions of time that are finite sums of its overtones: numbers, the turning wave, its square, and so on, and the same turning backwards. Sums, products and changes in time of such functions are again such functions. If such a function is zero for a short time, it is always zero (`always`). -/
namespace Wavesums
open Polynomial

/-- The turning wave with the frequency `f`. -/
noncomputable def wave (f t : ℝ) : ℂ := Complex.exp ((f * t : ℝ) * Complex.I)

variable {f : ℝ}

theorem wave_ne (f t : ℝ) : wave f t ≠ 0 := Complex.exp_ne_zero _

theorem wave_conj (f t : ℝ) : (starRingEnd ℂ) (wave f t) * wave f t = 1 := by
  rw [wave, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_add_cancel, Complex.exp_zero]

theorem wave_moves (f t : ℝ) : HasDerivAt (wave f) (Complex.I * f * wave f t) t := by
  have k := ((((hasDerivAt_id t).const_mul f).ofReal_comp).mul_const Complex.I).cexp
  refine k.congr_deriv ?_
  simp only [wave, id, mul_one]
  ring

/-- The strength of the wave at one time, by the turning wave. -/
theorem wave_cos (f t : ℝ) : wave f t * (2 * Real.cos (f * t) : ℝ) = wave f t ^ 2 + 1 := by
  have a : (Real.cos (f * t) : ℂ) = (wave f t + (starRingEnd ℂ) (wave f t)) / 2 := by
    rw [wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_cos, Complex.cos]
    congr 3
    ring
  push_cast at a ⊢
  rw [a]
  linear_combination wave_conj f t

/-- **The finite sums of overtones.** Times enough turns of the wave, the function is a polynomial of the turning wave. -/
noncomputable def Sums (f : ℝ) : Subalgebra ℂ (ℝ → ℂ) where
  carrier := {g | ∃ (n : ℕ) (p : ℂ[X]), ∀ t, wave f t ^ n * g t = p.eval (wave f t)}
  mul_mem' := by
    rintro g g' ⟨n, p, hp⟩ ⟨n', p', hp'⟩
    refine ⟨n + n', p * p', fun t => ?_⟩
    rw [eval_mul, ← hp, ← hp', Pi.mul_apply]
    ring
  add_mem' := by
    rintro g g' ⟨n, p, hp⟩ ⟨n', p', hp'⟩
    refine ⟨n + n', X ^ n' * p + X ^ n * p', fun t => ?_⟩
    rw [eval_add, eval_mul, eval_mul, ← hp, ← hp', Pi.add_apply, eval_pow, eval_pow, eval_X]
    ring
  algebraMap_mem' := fun c => ⟨0, C c, fun t => by simp⟩

theorem mem_iff {g : ℝ → ℂ} : g ∈ Sums f ↔ ∃ (n : ℕ) (p : ℂ[X]), ∀ t, wave f t ^ n * g t = p.eval (wave f t) := Iff.rfl

/-- The same with more turns. -/
theorem later {g : ℝ → ℂ} {n : ℕ} (h : ∃ p : ℂ[X], ∀ t, wave f t ^ n * g t = p.eval (wave f t)) {m : ℕ} (le : n ≤ m) : ∃ p : ℂ[X], ∀ t, wave f t ^ m * g t = p.eval (wave f t) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨X ^ (m - n) * p, fun t => ?_⟩
  rw [eval_mul, ← hp, eval_pow, eval_X, ← mul_assoc, ← pow_add, Nat.sub_add_cancel le]

/-- Finitely many such functions need only one number of turns. -/
theorem together {κ : Type*} [Finite κ] (g : κ → Sums f) : ∃ n : ℕ, ∀ k, ∃ p : ℂ[X], ∀ t, wave f t ^ n * (g k : ℝ → ℂ) t = p.eval (wave f t) := by
  have k : ∀ k, ∀ᶠ n in Filter.atTop, ∃ p : ℂ[X], ∀ t, wave f t ^ n * (g k : ℝ → ℂ) t = p.eval (wave f t) := fun k => by
    obtain ⟨n, h⟩ := (g k).2
    exact Filter.eventually_atTop.mpr ⟨n, fun m le => later h le⟩
  exact (Filter.eventually_all.mpr k).exists

theorem wave_mem (f : ℝ) : wave f ∈ Sums f := ⟨0, X, fun t => by simp⟩

theorem back_mem (f : ℝ) : (fun t => (starRingEnd ℂ) (wave f t)) ∈ Sums f := ⟨1, 1, fun t => by rw [pow_one, mul_comm, wave_conj, eval_one]⟩

/-- The force of the wave is such a sum. -/
theorem cos_mem (f σ : ℝ) : (fun t => ((2 * σ * Real.cos (f * t) : ℝ) : ℂ)) ∈ Sums f := by
  refine ⟨1, C (σ : ℂ) * (X ^ 2 + 1), fun t => ?_⟩
  have k := wave_cos f t
  rw [eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one, ← k]
  push_cast
  ring

theorem conj_mem {g : ℝ → ℂ} (h : g ∈ Sums f) : (fun t => (starRingEnd ℂ) (g t)) ∈ Sums f := by
  obtain ⟨n, p, hp⟩ := h
  have e : (fun t => (starRingEnd ℂ) (g t)) = wave f ^ n * (aeval (fun t => (starRingEnd ℂ) (wave f t)) (p.map (starRingEnd ℂ))) := by
    funext t
    have ev : (aeval (fun t => (starRingEnd ℂ) (wave f t)) (p.map (starRingEnd ℂ)) : ℝ → ℂ) t = (p.map (starRingEnd ℂ)).eval ((starRingEnd ℂ) (wave f t)) := by
      have := aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : ℝ => ℂ) t) (fun t => (starRingEnd ℂ) (wave f t)) (p.map (starRingEnd ℂ))
      rw [Pi.evalAlgHom_apply, Pi.evalAlgHom_apply] at this
      rw [← this, coe_aeval_eq_eval]
    rw [Pi.mul_apply, ev, eval_map, eval₂_at_apply, ← hp, Pi.pow_apply, map_mul, map_pow, ← mul_assoc, ← mul_pow, mul_comm (wave f t), wave_conj, one_pow, one_mul]
  rw [e]
  exact mul_mem (pow_mem (wave_mem f) n) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (back_mem f)) (aeval_mem_adjoin_singleton ℂ _))

/-- The turned back function. -/
noncomputable def bar (g : Sums f) : Sums f := ⟨fun t => (starRingEnd ℂ) ((g : ℝ → ℂ) t), conj_mem g.2⟩

/-- The value at one time. -/
noncomputable def at_time (t : ℝ) : Sums f →+* ℂ := (Pi.evalRingHom (fun _ : ℝ => ℂ) t).comp (Sums f).val.toRingHom

@[simp] theorem at_time_apply (t : ℝ) (g : Sums f) : at_time t g = (g : ℝ → ℂ) t := rfl

/-- **The change in time is such a sum again.** -/
theorem moves (g : Sums f) : ∃ g' : Sums f, ∀ t, HasDerivAt (g : ℝ → ℂ) ((g' : ℝ → ℂ) t) t := by
  obtain ⟨g, n, p, hp⟩ := g
  have shape : g = fun t => p.eval (wave f t) * (wave f t ^ n)⁻¹ := funext fun t => by
    rw [← hp, mul_comm, inv_mul_cancel_left₀ (pow_ne_zero n (wave_ne f t))]
  refine ⟨⟨fun t => Complex.I * f * (wave f t * (derivative p).eval (wave f t) - n * p.eval (wave f t)) * (wave f t ^ n)⁻¹, n, C (Complex.I * f) * (X * derivative p - (n : ℂ[X]) * p), fun t => ?_⟩, fun t => ?_⟩
  · rw [mul_comm, inv_mul_cancel_right₀ (pow_ne_zero n (wave_ne f t))]
    simp
  · change HasDerivAt g _ t
    rw [shape]
    have w := wave_ne f t
    have a := (p.hasDerivAt (wave f t)).comp t (wave_moves f t)
    have b : HasDerivAt (fun t => (wave f t ^ n)⁻¹) _ t := (hasDerivAt_inv (pow_ne_zero n w)).comp t ((wave_moves f t).fun_pow n)
    refine (a.mul b).congr_deriv ?_
    simp only [Function.comp]
    rcases n with _ | n
    · simp; ring
    · rw [Nat.add_sub_cancel]
      field_simp
      push_cast
      ring

/-- A short time already contains infinitely many positions of the wave. -/
theorem many (f0 : f ≠ 0) {T : Set ℝ} (o : IsOpen T) (ne : T.Nonempty) : (wave f '' T).Infinite := by
  obtain ⟨t, ht⟩ := ne
  obtain ⟨e, e0, he⟩ := Metric.isOpen_iff.mp o t ht
  have r0 : 0 < min e (1 / |f|) := lt_min e0 (by positivity)
  refine Set.Infinite.mono (Set.image_mono ((Metric.ball_subset_ball (min_le_left e (1 / |f|))).trans he)) ?_
  refine Set.Infinite.image ?_ ?_
  · intro a ha b hb ab
    rw [Real.ball_eq_Ioo] at ha hb
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp ab
    have h1 : f * a = f * b + n * (2 * Real.pi) := by
      have k : ((f * a : ℝ) : ℂ) * Complex.I = ((f * b + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hn]; push_cast; ring
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero k
    have near : |a - b| < 2 * (1 / |f|) := by
      have := min_le_right e (1 / |f|)
      rw [abs_lt]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have h2 : |f| * |a - b| = |(n : ℝ)| * (2 * Real.pi) := by
      rw [← abs_mul, mul_sub, h1, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos]
    have h3 : |(n : ℝ)| * (2 * Real.pi) < 2 := by
      rw [← h2]
      have := mul_lt_mul_of_pos_left near (abs_pos.mpr f0)
      rwa [show |f| * (2 * (1 / |f|)) = 2 by field_simp] at this
    have n0 : n = 0 := by
      by_contra z
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs z
      nlinarith [Real.two_le_pi]
    rw [n0, Int.cast_zero, zero_mul, add_zero] at h1
    exact mul_left_cancel₀ f0 h1
  · rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)

/-- Two polynomials that agree on the wave for a short time are the same. -/
theorem same (f0 : f ≠ 0) {T : Set ℝ} (o : IsOpen T) (ne : T.Nonempty) {p q : ℂ[X]} (h : ∀ t ∈ T, p.eval (wave f t) = q.eval (wave f t)) : p = q := by
  refine eq_of_infinite_eval_eq p q ((many f0 o ne).mono ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- **A sum of overtones that is zero for a short time is always zero.** -/
theorem always (f0 : f ≠ 0) {T : Set ℝ} (o : IsOpen T) (ne : T.Nonempty) {g : ℝ → ℂ} (hg : g ∈ Sums f) (h : ∀ t ∈ T, g t = 0) (t : ℝ) : g t = 0 := by
  obtain ⟨n, p, hp⟩ := hg
  have p0 : p = 0 := same f0 o ne fun t ht => by rw [← hp, h t ht, mul_zero, eval_zero]
  have k := hp t
  rw [p0, eval_zero] at k
  exact (mul_eq_zero.mp k).resolve_left (pow_ne_zero n (wave_ne f t))

#print axioms wave_ne
#print axioms wave_conj
#print axioms wave_moves
#print axioms wave_cos
#print axioms mem_iff
#print axioms later
#print axioms together
#print axioms wave_mem
#print axioms back_mem
#print axioms cos_mem
#print axioms conj_mem
#print axioms at_time_apply
#print axioms moves
#print axioms many
#print axioms same
#print axioms always
end Wavesums
