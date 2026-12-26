import One
import Sign

/- What the one constraint conserves, in which directions the conserved weight
   is positive, and how fast an excitation can pass between two parts. -/
namespace Flow
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign One
open Light hiding ray

variable {B : Type*} [CommRing B] [Algebra ℂ B] {bar : B →+* B}
  {p : Fin 4 → Derivation ℂ B B} {l : Fin 4 → Fin 4 → Derivation ℂ B B} {ψ : Pair → B} {μ ν : ℂ}

/-- The flow of the excitation in the first part along the four directions. -/
noncomputable def first (bar : B →+* B) (ψ : Pair → B) (k : Fin 4) : B :=
  ∑ a, ∑ b, bar (ψ (.inl a)) * (algebraMap ℂ B (rev (Pi.single k 1) a b) * ψ (.inl b))
/-- The flow of the excitation in the second part. -/
noncomputable def second (bar : B →+* B) (ψ : Pair → B) (k : Fin 4) : B :=
  ∑ a, ∑ b, bar (ψ (.inr a)) * (algebraMap ℂ B (pauli (Pi.single k 1) a b) * ψ (.inr b))
/-- The overlap of the two parts. -/
def overlap (bar : B →+* B) (ψ : Pair → B) : B := ∑ a, bar (ψ (.inl a)) * ψ (.inr a)

/-- What flows out of a point along the four directions together. -/
noncomputable def out (p : Fin 4 → Derivation ℂ B B) (J : Fin 4 → B) : B := ∑ k, sg B signs k * p k (J k)

theorem wave_split (W : ∀ s, wave p D (One.numbers μ ν) ψ s = 0) (a : Fin 2) :
    ∑ k, sg B signs k * ∑ b, algebraMap ℂ B (rev (Pi.single k 1) a b) * p k (ψ (.inl b)) = algebraMap ℂ B μ * ψ (.inr a) ∧
    ∑ k, sg B signs k * ∑ b, algebraMap ℂ B (pauli (Pi.single k 1) a b) * p k (ψ (.inr b)) = algebraMap ℂ B ν * ψ (.inl a) := by
  have h1 := W (.inr a)
  have h2 := W (.inl a)
  have one : ∀ (c : ℂ) (f : Fin 2 → B),
      ∑ b, algebraMap ℂ B c * algebraMap ℂ B ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b) * f b = algebraMap ℂ B c * f a := fun c f => by
    rw [sum_eq_single a (fun b _ h => by rw [Matrix.one_apply_ne (Ne.symm h), map_zero, mul_zero, zero_mul]) (by simp),
      Matrix.one_apply_eq, map_one, mul_one]
  constructor
  · simpa [wave, act, D, One.numbers, Fintype.sum_sum_type, one, sub_eq_zero, -Fin.sum_univ_two] using h1
  · simpa [wave, act, D, One.numbers, Fintype.sum_sum_type, one, sub_eq_zero, -Fin.sum_univ_two] using h2

/-- The two terms of a flow. -/
theorem halves (S : Conjugate bar p l) {H : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (hH : ∀ k, (H k)ᴴ = H k) {φ χ : Fin 2 → B}
    {c : B} (W : ∀ a, ∑ k, sg B signs k * ∑ b, algebraMap ℂ B (H k a b) * p k (φ b) = c * χ a) :
    out p (fun k => ∑ a, ∑ b, bar (φ a) * (algebraMap ℂ B (H k a b) * φ b)) =
      c * ∑ a, bar (φ a) * χ a + bar (c * ∑ a, bar (φ a) * χ a) := by
  let X : B := ∑ k, sg B signs k * ∑ a, ∑ b, bar (φ a) * (algebraMap ℂ B (H k a b) * p k (φ b))
  have hX : X = c * ∑ a, bar (φ a) * χ a := by
    have : X = ∑ a, bar (φ a) * ∑ k, sg B signs k * ∑ b, algebraMap ℂ B (H k a b) * p k (φ b) := by
      simp only [X, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun k _ => sum_congr rfl fun b _ => by ring
    rw [this, mul_sum]
    exact sum_congr rfl fun a _ => by rw [W]; ring
  have sb : ∀ k, bar (sg B signs k) = sg B signs k := fun k => by unfold sg; rw [S.num]; simp [signs]
  have hb : bar X = ∑ k, sg B signs k * ∑ a, ∑ b, p k (bar (φ a)) * (algebraMap ℂ B (H k a b) * φ b) := by
    simp only [X, map_sum, map_mul, sb, S.back, S.num]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [S.steps, show star (H k a b) = H k b a from congrFun (congrFun (hH k) b) a]; ring
  rw [← hX, hb, ← sum_add_distrib]
  unfold out
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_add, ← sum_add_distrib, map_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib, map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.map_algebraMap]
  simp only [smul_eq_mul]; ring

theorem rev_star (v : Fin 4 → ℝ) : (rev v)ᴴ = rev v := by
  show (ver _ _ _ _)ᴴ = ver _ _ _ _
  rw [ver]
  apply eight <;> simp

/-- **What leaves one part.** The excitation leaves the first part and enters
    the second, or the other way around, only where the parts overlap and the
    number μ is not zero. -/
theorem exchanged (S : Conjugate bar p l) (W : ∀ s, wave p D (One.numbers μ ν) ψ s = 0) :
    out p (first bar ψ) = algebraMap ℂ B μ * overlap bar ψ + bar (algebraMap ℂ B μ * overlap bar ψ) ∧
      out p (second bar ψ) = algebraMap ℂ B ν * bar (overlap bar ψ) + bar (algebraMap ℂ B ν * bar (overlap bar ψ)) := by
  have o : bar (overlap bar ψ) = ∑ a, bar (ψ (.inr a)) * ψ (.inl a) := by
    simp only [overlap, map_sum, map_mul, S.back]
    exact sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨halves S (fun k => rev_star _) fun a => (wave_split W a).1, ?_⟩
  rw [o]
  exact halves S (fun k => pauli_hermitian _) fun a => (wave_split W a).2

/-- **A conserved weight.** If the numbers μ and ν fit, a weighted sum of the
    two flows is conserved in every spacetime. -/
theorem conserved (S : Conjugate bar p l) (W : ∀ s, wave p D (One.numbers μ ν) ψ s = 0) {α β : ℝ} (fit : α * μ + β * star ν = 0) :
    out p (fun k => algebraMap ℂ B α * first bar ψ k + algebraMap ℂ B β * second bar ψ k) = 0 := by
  obtain ⟨h1, h2⟩ := exchanged S W
  have pull : out p (fun k => algebraMap ℂ B α * first bar ψ k + algebraMap ℂ B β * second bar ψ k) =
      algebraMap ℂ B α * out p (first bar ψ) + algebraMap ℂ B β * out p (second bar ψ) := by
    unfold out
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [map_add, Derivation.leibniz, Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp only [smul_eq_mul]; ring
  have f1 : algebraMap ℂ B α * algebraMap ℂ B μ + algebraMap ℂ B β * algebraMap ℂ B (star ν) = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, fit, map_zero]
  have f2 : algebraMap ℂ B α * algebraMap ℂ B (star μ) + algebraMap ℂ B β * algebraMap ℂ B ν = 0 := by
    have := congrArg star fit
    rw [star_add, star_mul', star_mul', star_star, star_zero] at this
    rw [← map_mul, ← map_mul, ← map_add, ← map_zero (algebraMap ℂ B), ← this]
    simp
  rw [pull, h1, h2]
  simp only [map_mul, S.num, S.back]
  linear_combination overlap bar ψ * f1 + bar (overlap bar ψ) * f2

/-! ## The values at a reading -/

variable {q : B →ₐ[ℂ] ℂ}

theorem first_value (hq : Actual bar q) (k : Fin 4) :
    q (first bar ψ k) = ((2 * form (Pi.single k 1) (ray fun a => q (ψ (.inl a))) : ℝ) : ℂ) := by
  rw [← between_rev, first, map_sum, sum_comm]
  simp only [map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [map_mul, map_mul, hq, AlgHom.commutes, show star (rev (Pi.single k 1) b a) = rev (Pi.single k 1) a b from
    congrFun (congrFun (rev_star _) a) b]
  show _ * (rev _ a b * _) = _
  ring

theorem second_value (hq : Actual bar q) (k : Fin 4) :
    q (second bar ψ k) = ((2 * form (Pi.single k 1) (yar fun a => q (ψ (.inr a))) : ℝ) : ℂ) := by
  rw [← between_pauli, second, map_sum]
  simp only [map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [map_mul, map_mul, hq, AlgHom.commutes]; rfl

theorem overlap_value (hq : Actual bar q) : q (overlap bar ψ) = star (fun a => q (ψ (.inl a))) ⬝ᵥ fun a => q (ψ (.inr a)) := by
  simp only [overlap, map_sum, map_mul, dotProduct]
  exact sum_congr rfl fun a _ => by rw [hq]; rfl

/-- **Which directions are time.** The weight along the direction v is
    positive for every state exactly if v leads to later events, slower than
    light. -/
theorem time (v : Fin 4 → ℝ) : (∀ w : Fin 2 → ℂ, w ≠ 0 → 0 < form v (ray w)) ↔ 0 < v 0 ∧ 0 < form v v := by
  have f : ∀ w : Fin 2 → ℂ, 2 * form v (ray w) = (v 0 - v 3) * ((w 0).re ^ 2 + (w 0).im ^ 2) +
      (v 0 + v 3) * ((w 1).re ^ 2 + (w 1).im ^ 2) - 2 * v 1 * ((w 0).re * (w 1).re + (w 0).im * (w 1).im) -
        2 * v 2 * ((w 0).re * (w 1).im - (w 0).im * (w 1).re) := fun w => by
    rw [form_four]; simp only [ray, Matrix.cons_val]; ring
  constructor
  · intro h
    have a := h ![1, 0] fun e => one_ne_zero (congrFun e 0)
    have b := h ![0, 1] fun e => one_ne_zero (congrFun e 1)
    have a' := f ![1, 0]
    have b' := f ![0, 1]
    simp at a' b'
    have pm : 0 < v 0 - v 3 := by linarith
    have pp : 0 < v 0 + v 3 := by linarith
    have c := h ![((v 0 + v 3 : ℝ) : ℂ), ⟨v 1, v 2⟩] fun e => by
      have := congrFun e 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at this
      linarith
    have c' := f ![((v 0 + v 3 : ℝ) : ℂ), ⟨v 1, v 2⟩]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_re, Complex.ofReal_im] at c'
    have e : 2 * form v (ray ![((v 0 + v 3 : ℝ) : ℂ), ⟨v 1, v 2⟩]) = (v 0 + v 3) * form v v := by
      rw [c', form_four]; ring
    refine ⟨by linarith, ?_⟩
    have : 0 < (v 0 + v 3) * form v v := by rw [← e]; linarith
    exact (mul_pos_iff_of_pos_left pp).mp this
  · rintro ⟨t, n⟩ w hw
    rw [form_four] at n
    have pp : 0 < v 0 + v 3 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have key : 2 * (v 0 + v 3) * form v (ray w) =
        (v 0 * v 0 - v 1 * v 1 - v 2 * v 2 - v 3 * v 3) * ((w 0).re ^ 2 + (w 0).im ^ 2) +
          (((v 0 + v 3) * (w 1).re - v 1 * (w 0).re + v 2 * (w 0).im) ^ 2 +
            ((v 0 + v 3) * (w 1).im - v 1 * (w 0).im - v 2 * (w 0).re) ^ 2) := by
      linear_combination (v 0 + v 3) * f w
    have pos : 0 < 2 * (v 0 + v 3) * form v (ray w) := by
      rw [key]
      by_cases z : w 0 = 0
      · have w1 : w 1 ≠ 0 := fun e => hw (by funext i; fin_cases i <;> assumption)
        have : 0 < (w 1).re ^ 2 + (w 1).im ^ 2 := by
          have := Complex.normSq_pos.mpr w1
          rw [Complex.normSq_apply] at this; nlinarith
        rw [z]; simp only [Complex.zero_re, Complex.zero_im]
        nlinarith [mul_pos (mul_pos pp pp) this]
      · have : 0 < (w 0).re ^ 2 + (w 0).im ^ 2 := by
          have := Complex.normSq_pos.mpr z
          rw [Complex.normSq_apply] at this; nlinarith
        nlinarith [mul_pos n this, sq_nonneg ((v 0 + v 3) * (w 1).re - v 1 * (w 0).re + v 2 * (w 0).im),
          sq_nonneg ((v 0 + v 3) * (w 1).im - v 1 * (w 0).im - v 2 * (w 0).re)]
    nlinarith

/-- The same directions are found from the second part. -/
theorem time_too (v : Fin 4 → ℝ) : (∀ w : Fin 2 → ℂ, w ≠ 0 → 0 < form v (yar w)) ↔ 0 < v 0 ∧ 0 < form v v := by
  have e : ∀ w : Fin 2 → ℂ, yar w = ray ![-star (w 1), star (w 0)] := fun w => by
    funext i; fin_cases i <;> simp [ray, yar] <;> ring
  have e' : ∀ w : Fin 2 → ℂ, ray w = yar ![star (w 1), -star (w 0)] := fun w => by
    funext i; fin_cases i <;> simp [ray, yar] <;> ring
  rw [← time v]
  constructor
  · intro h w hw
    rw [e']
    refine h _ fun z => hw ?_
    have z0 := congrFun z 0
    have z1 := congrFun z 1
    simp at z0 z1
    funext i; fin_cases i <;> assumption
  · intro h w hw
    rw [e]
    refine h _ fun z => hw ?_
    have z0 := congrFun z 0
    have z1 := congrFun z 1
    simp at z0 z1
    funext i; fin_cases i <;> assumption

/-- **What ten constraints allow.** Their numbers are -4 and -Λ. A weight that
    is positive in both parts fits them only if Λ is negative. -/
theorem negative (Λ : ℝ) : (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ (α : ℂ) * (-4) + β * star (-Λ : ℂ) = 0) ↔ Λ < 0 := by
  have c : ∀ α β : ℝ, (α : ℂ) * (-4) + β * star (-Λ : ℂ) = ((-(4 * α + β * Λ) : ℝ) : ℂ) := fun α β => by
    simp; ring
  constructor
  · rintro ⟨α, β, a, b, h⟩
    rw [c, Complex.ofReal_eq_zero] at h
    by_contra n
    nlinarith [mul_nonneg b.le (not_lt.mp n)]
  · intro h
    refine ⟨-Λ, 4, by linarith, by norm_num, ?_⟩
    rw [c, Complex.ofReal_eq_zero]; ring

/-- Two light rays together are slower than light by the overlap of the two
    states. -/
theorem together (w z : Fin 2 → ℂ) : form (ray w + yar z) (ray w + yar z) = Complex.normSq (star w ⬝ᵥ z) := by
  rw [form_four, Complex.normSq_apply]
  simp [ray, yar, dotProduct, Fin.sum_univ_two]
  ring

/-- The flow of the excitation in both parts together at a reading. -/
noncomputable def whole (q : B →ₐ[ℂ] ℂ) (ψ : Pair → B) : Fin 4 → ℝ :=
  ray (fun a => q (ψ (.inl a))) + yar fun a => q (ψ (.inr a))

/-- **How fast an excitation passes between two parts.** What leaves a part is
    at most twice the size of μ times the length of the whole flow, measured
    by the interval. Where the flow has the speed of light, nothing passes. -/
theorem rate (S : Conjugate bar p l) (W : ∀ s, wave p D (One.numbers μ ν) ψ s = 0) (hq : Actual bar q) :
    ‖q (out p (first bar ψ))‖ ≤ 2 * ‖μ‖ * Real.sqrt (form (whole q ψ) (whole q ψ)) := by
  rw [(exchanged S W).1, map_add, hq, map_mul, AlgHom.commutes, overlap_value hq]
  have n : Real.sqrt (form (whole q ψ) (whole q ψ)) = ‖star (fun a => q (ψ (.inl a))) ⬝ᵥ fun a => q (ψ (.inr a))‖ := by
    rw [whole, together, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [n]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_star, norm_mul]
  show _ * _ + _ * _ = _
  rw [show algebraMap ℂ ℂ μ = μ from rfl]; ring

#print axioms halves
#print axioms exchanged
#print axioms conserved
#print axioms time
#print axioms time_too
#print axioms negative
#print axioms together
#print axioms rate
end Flow
