import Cosmos
import Flow

/- States in the expanding universe. With the six idle constraints and one
   more, a pair swings its excitation from one part to the other as time
   passes. With all ten constraints the strength of the interaction would have
   to follow the expansion. -/
namespace Swing
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle Frame Expand Cosmos One
open Light hiding ray

variable (k m : ℝ) (χ : Fin 2 → ℂ)

/-- A state χ of the first part at rest in the universe, seen from a reading. -/
noncomputable def down : Fin 2 → Fun
  | 0 => u 1 1 * num (χ 0) - u 0 1 * num (χ 1)
  | 1 => u 0 0 * num (χ 1) - u 1 0 * num (χ 0)
/-- The same for the second part. -/
noncomputable def up (a : Fin 2) : Fun := w 0 a * num (χ 0) + w 1 a * num (χ 1)

theorem rev_entries (v : Fin 4 → ℝ) : rev v 0 0 = pauli v 1 1 ∧ rev v 0 1 = - pauli v 0 1 ∧ rev v 1 0 = - pauli v 1 0 ∧
    rev v 1 1 = pauli v 0 0 := by
  rw [pauli_her]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [rev, ver, her]

/-- How the states change along a direction v. -/
theorem P_down (v : Fin 4 → ℝ) : ∀ a, P k m v (down χ a) =
    num (1 / 2) * H * (num (pauli v a 0) * up χ 0 + num (pauli v a 1) * up χ 1 - now (X v) * down χ a) := by
  refine pair ?_ ?_ <;> refine look_ext fun x => ?_ <;>
    simp only [down, up, map_add, map_sub, Derivation.leibniz, D_num, P_u, om, now, along, X, smul_eq_mul, mul_zero, zero_add,
      map_mul, map_neg, look_num, look_u, look_w, look_z]
  · linear_combination ((1 / 2) * x.z 1 * (pauli v 0 0 * (star (x.G 0 0) * χ 0 + star (x.G 1 0) * χ 1) +
      pauli v 0 1 * (star (x.G 0 1) * χ 0 + star (x.G 1 1) * χ 1)) : ℂ) * x.det
  · linear_combination ((1 / 2) * x.z 1 * (pauli v 1 0 * (star (x.G 0 0) * χ 0 + star (x.G 1 0) * χ 1) +
      pauli v 1 1 * (star (x.G 0 1) * χ 0 + star (x.G 1 1) * χ 1)) : ℂ) * x.det

theorem P_up (v : Fin 4 → ℝ) : ∀ a, P k m v (up χ a) =
    num (1 / 2) * H * (num (rev v a 0) * down χ 0 + num (rev v a 1) * down χ 1 - now (X v) * up χ a) := by
  obtain ⟨r0, r1, r2, r3⟩ := rev_entries v
  have d' : ∀ x : Place, star (x.G 0 0) * star (x.G 1 1) - star (x.G 0 1) * star (x.G 1 0) = 1 := fun x => by
    have := congrArg star x.det
    simpa using this
  refine pair ?_ ?_ <;> refine look_ext fun x => ?_ <;>
    simp only [down, up, map_add, map_sub, Derivation.leibniz, D_num, P_w, om', now, along, X, smul_eq_mul, mul_zero, zero_add,
      map_mul, map_neg, look_num, look_u, look_w, look_z, r0, r1, r2, r3]
  · linear_combination ((1 / 2) * x.z 1 * (pauli v 1 1 * (x.G 1 1 * χ 0 - x.G 0 1 * χ 1) -
      pauli v 0 1 * (x.G 0 0 * χ 1 - x.G 1 0 * χ 0)) : ℂ) * d' x
  · linear_combination ((1 / 2) * x.z 1 * (pauli v 0 0 * (x.G 0 0 * χ 1 - x.G 1 0 * χ 0) -
      pauli v 1 0 * (x.G 1 1 * χ 0 - x.G 0 1 * χ 1)) : ℂ) * d' x

theorem axis (i : Fin 4) : (pauli (Pi.single i 1) 0 0 = ![1, 0, 0, 1] i ∧ pauli (Pi.single i 1) 0 1 = ![0, 1, -Complex.I, 0] i ∧
    pauli (Pi.single i 1) 1 0 = ![0, 1, Complex.I, 0] i ∧ pauli (Pi.single i 1) 1 1 = ![1, 0, 0, -1] i) ∧
    signs i = ![1, -1, -1, -1] i := by
  refine ⟨by fin_cases i <;> simp [pauli], ?_⟩
  fin_cases i <;> simp [signs, show Light.sign 3 0 = 1 from rfl, show Light.sign 3 1 = -1 from rfl,
    show Light.sign 3 2 = -1 from rfl, show Light.sign 3 3 = -1 from rfl]

/-- The time of the universe takes the state of one part to that of the
    other. -/
theorem time_down : ∀ a, ∑ i, sg Fun signs i * (T i * (num (rev (Pi.single i 1) a 0) * down χ 0 +
    num (rev (Pi.single i 1) a 1) * down χ 1)) = up χ a := by
  have q : ∀ x i, look x (sg Fun signs i) = signs i := fun x i => AlgHom.commutes _ _
  refine pair ?_ ?_ <;> refine look_ext fun x => ?_ <;> rw [map_sum] <;>
    simp only [T, down, up, now, X, map_add, map_sub, map_mul, look_u, look_w, look_num, q, (rev_entries _).1,
      (rev_entries _).2.1, (rev_entries _).2.2.1, (rev_entries _).2.2.2, (axis _).1.1, (axis _).1.2.1, (axis _).1.2.2.1,
      (axis _).1.2.2.2, (axis _).2, Fin.sum_univ_four, Matrix.cons_val] <;> ring_nf <;> simp only [Complex.I_sq]
  · linear_combination (star (x.G 0 0) * χ 0 + star (x.G 1 0) * χ 1) * x.det
  · linear_combination (star (x.G 0 1) * χ 0 + star (x.G 1 1) * χ 1) * x.det

theorem time_up : ∀ a, ∑ i, sg Fun signs i * (T i * (num (pauli (Pi.single i 1) a 0) * up χ 0 +
    num (pauli (Pi.single i 1) a 1) * up χ 1)) = down χ a := by
  have q : ∀ x i, look x (sg Fun signs i) = signs i := fun x i => AlgHom.commutes _ _
  have d' : ∀ x : Place, star (x.G 0 0) * star (x.G 1 1) - star (x.G 0 1) * star (x.G 1 0) = 1 := fun x => by
    have := congrArg star x.det
    simpa using this
  refine pair ?_ ?_ <;> refine look_ext fun x => ?_ <;> rw [map_sum] <;>
    simp only [T, down, up, now, X, map_add, map_sub, map_mul, look_u, look_w, look_num, q, (axis _).1.1, (axis _).1.2.1,
      (axis _).1.2.2.1, (axis _).1.2.2.2, (axis _).2, Fin.sum_univ_four, Matrix.cons_val] <;> ring_nf <;> simp only [Complex.I_sq]
  · linear_combination (x.G 1 1 * χ 0 - x.G 0 1 * χ 1) * d' x
  · linear_combination (x.G 0 0 * χ 1 - x.G 1 0 * χ 0) * d' x

/-- Twice the same direction gives a number. -/
theorem back (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (A' : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ i, A i * A' i = signs i • 1)
    (y : Fin 2 → Fun) (a : Fin 2) : ∑ i, sg Fun signs i * (num (A i a 0) * (num (A' i 0 0) * y 0 + num (A' i 0 1) * y 1) +
      num (A i a 1) * (num (A' i 1 0) * y 0 + num (A' i 1 1) * y 1)) = 4 * y a := by
  have e : ∀ i b, num (A i a 0) * num (A' i 0 b) + num (A i a 1) * num (A' i 1 b) = (if a = b then sg Fun signs i else 0 : Fun) :=
    fun i b => by
      have := congrFun (congrFun (h i) a) b
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
      unfold sg
      rw [← num_eq, ← num_eq, ← num_eq, ← num_eq, ← map_mul, ← map_mul, ← map_add, this]
      split_ifs <;> simp
  have one : ∀ i, sg Fun signs i * (num (A i a 0) * (num (A' i 0 0) * y 0 + num (A' i 0 1) * y 1) +
      num (A i a 1) * (num (A' i 1 0) * y 0 + num (A' i 1 1) * y 1)) = y a := fun i => by
    have e0 := e i 0
    have e1 := e i 1
    obtain h | h : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · subst h
      rw [if_pos rfl] at e0
      rw [if_neg (by decide)] at e1
      linear_combination sg Fun signs i * (y 0 * e0 + y 1 * e1) + y 0 * Cosmos.sq i
    · subst h
      rw [if_neg (by decide)] at e0
      rw [if_pos rfl] at e1
      linear_combination sg Fun signs i * (y 0 * e0 + y 1 * e1) + y 1 * Cosmos.sq i
  simp only [one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

variable {k m χ}

/-- What the one constraint gives for a state of this form. -/
theorem collect {f g : Fin 2 → Fun} {α β α' β' : Fun}
    (hf : ∀ i a, p k m i (f a) = α * (num (pauli (Pi.single i 1) a 0) * up χ 0 + num (pauli (Pi.single i 1) a 1) * up χ 1) + β * (T i * down χ a))
    (hg : ∀ i a, p k m i (g a) = α' * (num (rev (Pi.single i 1) a 0) * down χ 0 + num (rev (Pi.single i 1) a 1) * down χ 1) + β' * (T i * up χ a))
    (a : Fin 2) :
    ∑ i, sg Fun signs i * ∑ b, algebraMap ℂ Fun (rev (Pi.single i 1) a b) * p k m i (f b) = (4 * α + β) * up χ a ∧
      ∑ i, sg Fun signs i * ∑ b, algebraMap ℂ Fun (pauli (Pi.single i 1) a b) * p k m i (g b) = (4 * α' + β') * down χ a := by
  constructor
  · have b := back _ _ (fun i => (square i).2) (up χ) a
    have t := time_down χ a
    calc _ = α * ∑ i, sg Fun signs i * (num (rev (Pi.single i 1) a 0) * (num (pauli (Pi.single i 1) 0 0) * up χ 0 +
          num (pauli (Pi.single i 1) 0 1) * up χ 1) + num (rev (Pi.single i 1) a 1) * (num (pauli (Pi.single i 1) 1 0) * up χ 0 +
          num (pauli (Pi.single i 1) 1 1) * up χ 1)) + β * ∑ i, sg Fun signs i * (T i * (num (rev (Pi.single i 1) a 0) * down χ 0 +
          num (rev (Pi.single i 1) a 1) * down χ 1)) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [Fin.sum_univ_two, hf, hf, num_eq, num_eq]; ring
      _ = _ := by rw [b, t]; ring
  · have b := back _ _ (fun i => (square i).1) (down χ) a
    have t := time_up χ a
    calc _ = α' * ∑ i, sg Fun signs i * (num (pauli (Pi.single i 1) a 0) * (num (rev (Pi.single i 1) 0 0) * down χ 0 +
          num (rev (Pi.single i 1) 0 1) * down χ 1) + num (pauli (Pi.single i 1) a 1) * (num (rev (Pi.single i 1) 1 0) * down χ 0 +
          num (rev (Pi.single i 1) 1 1) * down χ 1)) + β' * ∑ i, sg Fun signs i * (T i * (num (pauli (Pi.single i 1) a 0) * up χ 0 +
          num (pauli (Pi.single i 1) a 1) * up χ 1)) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [Fin.sum_univ_two, hg, hg, num_eq, num_eq]; ring
      _ = _ := by rw [b, t]; ring

/-! ## A state in which time passes -/

variable (χ)

/-- The state of the pair. The numbers z 6 and z 7 are the coordinates of the
    hand of a clock, and z 5 thins the state out as the universe grows. -/
noncomputable def ψ : Pair → Fun := Sum.elim (fun a => z 5 * z 6 * down χ a) fun a => z 5 * z 7 * up χ a

variable (k m)

theorem p_z5 (i : Fin 4) : p k m i (z 5) = -(num (3 / 2) * H * T i * z 5) := P_z k m _ 5
theorem p_z6 (i : Fin 4) : p k m i (z 6) = num m * T i * z 7 := P_z k m _ 6
theorem p_z7 (i : Fin 4) : p k m i (z 7) = -(num m * T i * z 6) := P_z k m _ 7
theorem p_z8 (i : Fin 4) : p k m i (z 8) = num (1 / 2) * H * T i * z 8 := P_z k m _ 8

theorem L_down (h : Skew 3) : ∀ a, L h (down χ a) = -(num (gen h a 0) * down χ 0 + num (gen h a 1) * down χ 1) := by
  have t := gen_trace h
  refine pair ?_ ?_ <;> refine look_ext fun x => ?_ <;>
    simp only [down, map_add, map_sub, map_neg, Derivation.leibniz, D_num, L_u, smul_eq_mul, mul_zero, zero_add, map_mul, look_u,
      look_num, t] <;> ring
theorem L_up (h : Skew 3) : ∀ a, L h (up χ a) = num (star (gen h 0 a)) * up χ 0 + num (star (gen h 1 a)) * up χ 1 := by
  refine pair ?_ ?_ <;> refine look_ext fun x => ?_ <;>
    simp only [up, map_add, Derivation.leibniz, D_num, L_w, smul_eq_mul, mul_zero, zero_add, map_mul, look_w, look_num] <;> ring

theorem act_E (h : Skew 3) (φ : Pair → Fun) (a : Fin 2) :
    act (E h) φ (.inl a) = num (gen h a 0) * φ (.inl 0) + num (gen h a 1) * φ (.inl 1) ∧
      act (E h) φ (.inr a) = -(num (star (gen h 0 a)) * φ (.inr 0) + num (star (gen h 1 a)) * φ (.inr 1)) := by
  constructor
  · refine look_ext fun x => ?_
    simp [act, E, Fintype.sum_sum_type, Fin.sum_univ_two, num_eq]
  · refine look_ext fun x => ?_
    simp [act, E, Fintype.sum_sum_type, Fin.sum_univ_two, num_eq]
    ring

theorem idle_of {f g : Fun} (hf : ∀ h, L h f = 0) (hg : ∀ h, L h g = 0) (i j : Fin 4) (s : Pair) :
    One.idle l i j (Sum.elim (fun a => f * down χ a) fun a => g * up χ a) s = 0 := by
  rcases s with a | a
  · rw [One.idle, (act_E _ _ _).1]
    simp only [l, Sum.elim_inl, Derivation.leibniz, hf, L_down, smul_eq_mul]
    ring
  · rw [One.idle, (act_E _ _ _).2]
    simp only [l, Sum.elim_inr, Derivation.leibniz, hg, L_up, smul_eq_mul]
    ring

/-- The one constraint, written for the two parts. -/
theorem join {φ : Pair → Fun} {μ ν : ℂ}
    (h1 : ∀ a, ∑ i, sg Fun signs i * ∑ b, algebraMap ℂ Fun (rev (Pi.single i 1) a b) * p k m i (φ (.inl b)) = num μ * φ (.inr a))
    (h2 : ∀ a, ∑ i, sg Fun signs i * ∑ b, algebraMap ℂ Fun (pauli (Pi.single i 1) a b) * p k m i (φ (.inr b)) = num ν * φ (.inl a)) :
    ∀ s, wave (p k m) One.D (One.numbers μ ν) φ s = 0 := by
  have one : ∀ (c : ℂ) (a : Fin 2) (f : Fin 2 → Fun),
      ∑ b, algebraMap ℂ Fun c * algebraMap ℂ Fun ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b) * f b = num c * f a := fun c a f => by
    rw [sum_eq_single a (fun b _ h => by rw [Matrix.one_apply_ne (Ne.symm h), map_zero, mul_zero, zero_mul]) (by simp),
      Matrix.one_apply_eq, map_one, mul_one, num_eq]
  rintro (a | a)
  · simpa [wave, act, One.D, One.numbers, Fintype.sum_sum_type, one, sub_eq_zero, -Fin.sum_univ_two] using h2 a
  · simpa [wave, act, One.D, One.numbers, Fintype.sum_sum_type, one, sub_eq_zero, -Fin.sum_univ_two] using h1 a

/-- **A state that obeys seven constraints.** The pair obeys the six idle
    constraints and the one that fits every spacetime, with the numbers m
    and -m. -/
theorem seven : (∀ i j s, One.idle l i j (ψ χ) s = 0) ∧ ∀ s, wave (p k m) One.D (One.numbers m (-m)) (ψ χ) s = 0 := by
  have hf : ∀ i a, p k m i (ψ χ (.inl a)) = num (1 / 2) * H * (z 5 * z 6) * (num (pauli (Pi.single i 1) a 0) * up χ 0 +
      num (pauli (Pi.single i 1) a 1) * up χ 1) + (num m * z 5 * z 7 - num 2 * H * (z 5 * z 6)) * (T i * down χ a) := fun i a => by
    show p k m i (z 5 * z 6 * down χ a) = _
    rw [Derivation.leibniz, Derivation.leibniz, p_z5, p_z6, show p k m i (down χ a) = _ from P_down k m χ _ a]
    refine look_ext fun x => ?_
    simp only [smul_eq_mul, map_add, map_sub, map_neg, map_mul, look_num, T]; ring
  have hg : ∀ i a, p k m i (ψ χ (.inr a)) = num (1 / 2) * H * (z 5 * z 7) * (num (rev (Pi.single i 1) a 0) * down χ 0 +
      num (rev (Pi.single i 1) a 1) * down χ 1) + (-(num m * z 5 * z 6) - num 2 * H * (z 5 * z 7)) * (T i * up χ a) := fun i a => by
    show p k m i (z 5 * z 7 * up χ a) = _
    rw [Derivation.leibniz, Derivation.leibniz, p_z5, p_z7, show p k m i (up χ a) = _ from P_up k m χ _ a]
    refine look_ext fun x => ?_
    simp only [smul_eq_mul, map_add, map_sub, map_neg, map_mul, look_num, T]; ring
  refine ⟨fun i j s => ?_, ?_⟩
  · refine idle_of χ (fun h => ?_) (fun h => ?_) i j s <;> rw [Derivation.leibniz, L_z, L_z, smul_zero, smul_zero, add_zero]
  · refine join k m (fun a => ((collect hf hg a).1).trans ?_) fun a => ((collect hf hg a).2).trans ?_ <;>
      refine look_ext fun x => ?_ <;> simp only [ψ, Sum.elim_inl, Sum.elim_inr, map_mul, map_add, map_sub, map_neg, look_num, map_ofNat] <;> ring

/-- **Nothing is lost.** The flows of the two parts together are conserved. -/
theorem kept : Flow.out (p k m) (fun i => algebraMap ℂ Fun (1 : ℝ) * Flow.first bar (ψ χ) i +
    algebraMap ℂ Fun (1 : ℝ) * Flow.second bar (ψ χ) i) = 0 :=
  Flow.conserved (conjugate k m) (seven k m χ).2 (by simp)

/-- How much of the excitation is in each part, along the time of the
    universe. -/
theorem amounts (f g : Fun) :
    ∑ i, sg Fun signs i * (T i * Flow.first bar (Sum.elim (fun a => f * down χ a) fun a => g * up χ a) i) =
      bar f * f * num (star (χ 0) * χ 0 + star (χ 1) * χ 1) ∧
    ∑ i, sg Fun signs i * (T i * Flow.second bar (Sum.elim (fun a => f * down χ a) fun a => g * up χ a) i) =
      bar g * g * num (star (χ 0) * χ 0 + star (χ 1) * χ 1) := by
  have d' : ∀ x : Place, star (x.G 0 0) * star (x.G 1 1) - star (x.G 0 1) * star (x.G 1 0) = 1 := fun x => by
    have := congrArg star x.det
    simpa using this
  constructor
  · have e : ∑ i, sg Fun signs i * (T i * Flow.first bar (Sum.elim (fun a => f * down χ a) fun a => g * up χ a) i) =
        bar f * f * ∑ a, bar (down χ a) * ∑ i, sg Fun signs i * (T i * (num (rev (Pi.single i 1) a 0) * down χ 0 +
          num (rev (Pi.single i 1) a 1) * down χ 1)) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [Flow.first, Sum.elim_inl, Fin.sum_univ_two, map_mul, num_eq]; ring
    rw [e]
    simp only [time_down, Fin.sum_univ_two]
    refine look_ext fun x => ?_
    simp only [down, up, map_mul, map_add, map_sub, look_bar, look_u, look_w, look_num]
    linear_combination star (look x f) * look x f * (star (χ 0) * χ 0 + star (χ 1) * χ 1) * d' x
  · have e : ∑ i, sg Fun signs i * (T i * Flow.second bar (Sum.elim (fun a => f * down χ a) fun a => g * up χ a) i) =
        bar g * g * ∑ a, bar (up χ a) * ∑ i, sg Fun signs i * (T i * (num (pauli (Pi.single i 1) a 0) * up χ 0 +
          num (pauli (Pi.single i 1) a 1) * up χ 1)) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [Flow.second, Sum.elim_inr, Fin.sum_univ_two, map_mul, num_eq]; ring
    rw [e]
    simp only [time_up, Fin.sum_univ_two]
    refine look_ext fun x => ?_
    simp only [down, up, map_mul, map_add, map_sub, look_bar, look_u, look_w, look_num, star_star]
    linear_combination star (look x g) * look x g * (star (χ 0) * χ 0 + star (χ 1) * χ 1) * x.det

/-- Every direction slower than light has a part along the time of the
    universe. -/
theorem leads {v : Fin 4 → ℝ} (hv : 0 < form v v) (x : Place) : look x (now (X v)) ≠ 0 := by
  intro h
  have e := congrArg (look x) (inner v v)
  have r0 := look_X x v 0 0
  have r1 := look_X x v 0 1
  simp only [now, map_add, map_sub, map_mul, look_num] at h e
  have s : look x (X v 1 1) = - look x (X v 0 0) := by linear_combination 2 * h
  obtain ⟨t, ht⟩ := real_of r0
  rw [s, ← r1, ht] at e
  have e' : ((-(2 * t * t) - 2 * Complex.normSq (look x (X v 0 1)) : ℝ) : ℂ) = ((2 * form v v : ℝ) : ℂ) := by
    rw [← e]
    push_cast
    rw [← Complex.mul_conj]
    simp only [← Complex.star_def]; ring
  have := Complex.ofReal_injective e'
  nlinarith [Complex.normSq_nonneg (look x (X v 0 1)), mul_self_nonneg t]

/-- **Time passes for the pair.** Along every direction slower than light, the
    excitation is on its way from one part to the other. -/
theorem passes (hm : m ≠ 0) {v : Fin 4 → ℝ} (hv : 0 < form v v) (x : Place) (hx : x.z 6 ≠ 0 ∨ x.z 7 ≠ 0) :
    look x (P k m v (z 6)) ≠ 0 ∨ look x (P k m v (z 7)) ≠ 0 := by
  have n := leads hv x
  have c : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [show P k m v (z 6) = num m * now (X v) * z 7 from P_z k m _ 6, show P k m v (z 7) = -(num m * now (X v) * z 6) from P_z k m _ 7]
  simp only [map_mul, map_neg, look_num, look_z, neg_ne_zero]
  rcases hx with h | h
  · exact .inr (mul_ne_zero (mul_ne_zero c n) (Complex.ofReal_ne_zero.mpr h))
  · exact .inl (mul_ne_zero (mul_ne_zero c n) (Complex.ofReal_ne_zero.mpr h))

/-! ## All ten constraints, with a strength that varies -/

/-- The state for all ten constraints. -/
noncomputable def ψ' : Pair → Fun := Sum.elim (fun a => z 8 * down χ a) fun a => z 8 * up χ a

/-- **Ten constraints, if the strength follows the expansion.** -/
theorem ten : (∀ i j s, One.idle l i j (ψ' χ) s = 0) ∧
    (∀ i a, p k m i (ψ' χ (.inl a)) = num (1 / 2) * H * ∑ b, num (pauli (Pi.single i 1) a b) * ψ' χ (.inr b)) ∧
    ∀ i a, p k m i (ψ' χ (.inr a)) = num (1 / 2) * H * ∑ b, num (rev (Pi.single i 1) a b) * ψ' χ (.inl b) := by
  refine ⟨fun i j s => ?_, fun i a => ?_, fun i a => ?_⟩
  · refine idle_of χ (fun h => ?_) (fun h => ?_) i j s <;> rw [L_z]
  · show p k m i (z 8 * down χ a) = _ * ∑ b, _ * (z 8 * up χ b)
    rw [Derivation.leibniz, p_z8, show p k m i (down χ a) = _ from P_down k m χ _ a, Fin.sum_univ_two]
    simp only [smul_eq_mul, T]; ring
  · show p k m i (z 8 * up χ a) = _ * ∑ b, _ * (z 8 * down χ b)
    rw [Derivation.leibniz, p_z8, show p k m i (up χ a) = _ from P_up k m χ _ a, Fin.sum_univ_two]
    simp only [smul_eq_mul, T]; ring

/-- The excitation is not conserved. Both parts gain at every place. -/
theorem grows : Flow.out (p k m) (Flow.first bar (ψ' χ)) = num 4 * H * (z 8 * z 8) * num (star (χ 0) * χ 0 + star (χ 1) * χ 1) ∧
    Flow.out (p k m) (Flow.second bar (ψ' χ)) = num 4 * H * (z 8 * z 8) * num (star (χ 0) * χ 0 + star (χ 1) * χ 1) := by
  obtain ⟨-, h1, h2⟩ := ten k m χ
  have d' : ∀ x : Place, star (x.G 0 0) * star (x.G 1 1) - star (x.G 0 1) * star (x.G 1 0) = 1 := fun x => by
    have := congrArg star x.det
    simpa using this
  have W1 : ∀ a, ∑ i, sg Fun signs i * ∑ b, algebraMap ℂ Fun (rev (Pi.single i 1) a b) * p k m i (ψ' χ (.inl b)) =
      num 2 * H * ψ' χ (.inr a) := fun a => by
    have b := back _ _ (fun i => (square i).2) (fun b => ψ' χ (.inr b)) a
    calc _ = num (1 / 2) * H * ∑ i, sg Fun signs i * (num (rev (Pi.single i 1) a 0) * (num (pauli (Pi.single i 1) 0 0) * ψ' χ (.inr 0) +
          num (pauli (Pi.single i 1) 0 1) * ψ' χ (.inr 1)) + num (rev (Pi.single i 1) a 1) * (num (pauli (Pi.single i 1) 1 0) * ψ' χ (.inr 0) +
          num (pauli (Pi.single i 1) 1 1) * ψ' χ (.inr 1))) := by
            rw [mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [Fin.sum_univ_two, h1, h1, num_eq, num_eq, Fin.sum_univ_two, Fin.sum_univ_two]; ring
      _ = _ := by
            rw [b]; refine look_ext fun x => ?_
            simp only [map_mul, look_num, map_ofNat]; ring
  have W2 : ∀ a, ∑ i, sg Fun signs i * ∑ b, algebraMap ℂ Fun (pauli (Pi.single i 1) a b) * p k m i (ψ' χ (.inr b)) =
      num 2 * H * ψ' χ (.inl a) := fun a => by
    have b := back _ _ (fun i => (square i).1) (fun b => ψ' χ (.inl b)) a
    calc _ = num (1 / 2) * H * ∑ i, sg Fun signs i * (num (pauli (Pi.single i 1) a 0) * (num (rev (Pi.single i 1) 0 0) * ψ' χ (.inl 0) +
          num (rev (Pi.single i 1) 0 1) * ψ' χ (.inl 1)) + num (pauli (Pi.single i 1) a 1) * (num (rev (Pi.single i 1) 1 0) * ψ' χ (.inl 0) +
          num (rev (Pi.single i 1) 1 1) * ψ' χ (.inl 1))) := by
            rw [mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [Fin.sum_univ_two, h2, h2, num_eq, num_eq, Fin.sum_univ_two, Fin.sum_univ_two]; ring
      _ = _ := by
            rw [b]; refine look_ext fun x => ?_
            simp only [map_mul, look_num, map_ofNat]; ring
  constructor
  · refine (Flow.halves (conjugate k m) (fun i => Flow.rev_star _) W1).trans ?_
    refine look_ext fun x => ?_
    simp only [ψ', Sum.elim_inl, Sum.elim_inr, down, up, Fin.sum_univ_two, map_mul, map_add, map_sub, look_bar, look_u, look_w,
      look_num, look_z, star_real, star_star, star_ofNat]
    linear_combination (4 * x.z 1 * (x.z 8 * x.z 8) * (star (χ 0) * χ 0 + star (χ 1) * χ 1) : ℂ) * (d' x + x.det) / 2
  · refine (Flow.halves (conjugate k m) (fun i => pauli_hermitian _) W2).trans ?_
    refine look_ext fun x => ?_
    simp only [ψ', Sum.elim_inl, Sum.elim_inr, down, up, Fin.sum_univ_two, map_mul, map_add, map_sub, look_bar, look_u, look_w,
      look_num, look_z, star_real, star_star, star_ofNat]
    linear_combination (4 * x.z 1 * (x.z 8 * x.z 8) * (star (χ 0) * χ 0 + star (χ 1) * χ 1) : ℂ) * (d' x + x.det) / 2

#print axioms P_down
#print axioms P_up
#print axioms collect
#print axioms seven
#print axioms kept
#print axioms amounts
#print axioms leads
#print axioms passes
#print axioms ten
#print axioms grows
end Swing
