import Kept

/- The curvature of the universe of `Wave`, in the frame of the wave. -/
namespace Seen
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle Frame Motion Wave Kept
open Light hiding ray

variable (α ε : ℝ)

theorem P_om (v : Fin 4 → ℝ) (Y : Fin 2 → Fin 2 → Fun) :
    ∀ a b, P α ε v (om α ε Y a b) = om α ε (fun c d => P α ε v (Y c d)) a b := by
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;>
    simp only [om, ex, ey, Derivation.leibniz, D_num, map_add, map_sub, map_neg, smul_eq_mul, mul_zero, add_zero]
theorem P_om' (v : Fin 4 → ℝ) (Y : Fin 2 → Fin 2 → Fun) :
    ∀ a b, P α ε v (om' α ε Y a b) = om' α ε (fun c d => P α ε v (Y c d)) a b := by
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;>
    simp only [om', ex, ey, Derivation.leibniz, D_num, map_add, map_sub, map_neg, smul_eq_mul, mul_zero, add_zero]

/-- The matrix of a direction in the frame of the wave. -/
theorem X_at {x : Place} (h : x.G = 1) (v : Fin 4 → ℝ) : look x (X v 0 0) = v 0 + v 3 ∧ look x (X v 0 1) = v 1 - v 2 * Complex.I ∧
    look x (X v 1 0) = v 1 + v 2 * Complex.I ∧ look x (X v 1 1) = v 0 - v 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [X, h, pauli]

/-- The four numbers of a direction and of the turn of the basis along it. -/
theorem om_at {x : Place} (h : x.G = 1) (v : Fin 4 → ℝ) : look x (ex (X v)) = v 1 ∧ look x (ey (X v)) = v 2 ∧
    look x (om α ε (X v) 0 1) = (v 0 + v 3 + ε * (v 0 - v 3)) / 2 ∧ look x (om α ε (X v) 1 0) = (v 0 - v 3) / 2 ∧
    look x (om' α ε (X v) 0 1) = (v 0 + v 3 + ε * (v 0 - v 3)) / 2 ∧ look x (om' α ε (X v) 1 0) = (v 0 - v 3) / 2 := by
  obtain ⟨a0, a1, a2, a3⟩ := X_at h v
  have I2 := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [om, om', ex, ey, map_add, map_sub, map_mul, look_num, a0, a1, a2, a3]
  · ring
  · linear_combination -(v 2 : ℂ) * I2
  all_goals ring

theorem P_X_at {x : Place} (h : x.G = 1) (v v' : Fin 4 → ℝ) :
    look x (P α ε v (X v' 0 0)) = -(α - 1) * v 1 * (v' 0 + v' 3) + (v 0 + v 3 + ε * (v 0 - v 3)) * v' 1 ∧
    look x (ex fun c d => P α ε v (X v' c d)) = -(v 2 * v' 2) + ((v 0 + v 3) * (v' 0 - v' 3) + (v' 0 + v' 3) * (v 0 - v 3) +
      ε * (v 0 - v 3) * (v' 0 - v' 3)) / 2 ∧
    look x (ey fun c d => P α ε v (X v' c d)) = v 2 * v' 1 ∧
    look x (P α ε v (X v' 1 1)) = (v 0 - v 3) * v' 1 + (α - 1) * v 1 * (v' 0 - v' 3) := by
  obtain ⟨b0, b1, b2, b3⟩ := X_at h v'
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := om_at α ε h v
  have d0 : look x (om α ε (X v) 0 0) = -((α - 1) / 2 * v 1 + Complex.I / 2 * v 2) := by
    simp only [om, map_neg, map_add, map_mul, look_num, c0, c1]
  have d1 : look x (om α ε (X v) 1 1) = (α - 1) / 2 * v 1 + Complex.I / 2 * v 2 := by
    simp only [om, map_add, map_mul, look_num, c0, c1]
  have d2 : look x (om' α ε (X v) 0 0) = -((α - 1) / 2 * v 1 - Complex.I / 2 * v 2) := by
    simp only [om', map_neg, map_sub, map_mul, look_num, c0, c1]
  have d3 : look x (om' α ε (X v) 1 1) = (α - 1) / 2 * v 1 - Complex.I / 2 * v 2 := by
    simp only [om', map_sub, map_mul, look_num, c0, c1]
  have I2 := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [ex, ey, P_X, map_add, map_sub, map_mul, look_num, b0, b1, b2, b3, c2, c3, c4, c5, d0, d1, d2, d3]
  · linear_combination (v 2 * v' 2 - v 2 * v' 2 : ℂ) * I2
  · linear_combination (v 2 * v' 2 : ℂ) * I2
  · linear_combination -(v 2 * v' 1 : ℂ) * I2
  · linear_combination (v 2 * v' 2 - v 2 * v' 2 : ℂ) * I2

/-- The ray of the wave, with the signs of the interval, and its profile. -/
def κ (v : Fin 4 → ℝ) : ℝ := v 0 - v 3

theorem turned_at {x : Place} (h : x.G = 1) (v v' : Fin 4 → ℝ) :
    look x (turned (P α ε) (fun v => om α ε (X v)) v v' 0 0) = Complex.I / 2 * (v 1 * v' 2 - v' 1 * v 2) -
      ((v 0 + v 3) * (v' 0 - v' 3) - (v' 0 + v' 3) * (v 0 - v 3)) / 4 ∧
    look x (turned (P α ε) (fun v => om α ε (X v)) v v' 0 1) = -((v 1 * (v' 0 + v' 3) - v' 1 * (v 0 + v 3)) / 2) +
      ε * (α - 2) * (v 1 * (v' 0 - v' 3) - v' 1 * (v 0 - v 3)) + Complex.I / 2 * (v 2 * (v' 0 + v' 3) - v' 2 * (v 0 + v 3) +
        ε * (v 2 * (v' 0 - v' 3) - v' 2 * (v 0 - v 3))) ∧
    look x (turned (P α ε) (fun v => om α ε (X v)) v v' 1 0) = -((v 1 * (v' 0 - v' 3) - v' 1 * (v 0 - v 3)) / 2) -
      Complex.I / 2 * (v 2 * (v' 0 - v' 3) - v' 2 * (v 0 - v 3)) := by
  obtain ⟨a0, a1, a2, a3⟩ := P_X_at α ε h v v'
  obtain ⟨b0, b1, b2, b3⟩ := P_X_at α ε h v' v
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := om_at α ε h v
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := om_at α ε h v'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [turned, P_om, map_add, map_sub, map_mul, c2, c3, d2, d3] <;>
    simp only [om, map_add, map_neg, map_mul, look_num, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, d0, d1] <;> ring

theorem turned'_at {x : Place} (h : x.G = 1) (v v' : Fin 4 → ℝ) :
    look x (turned (P α ε) (fun v => om' α ε (X v)) v v' 0 0) = -(Complex.I / 2 * (v 1 * v' 2 - v' 1 * v 2)) -
      ((v 0 + v 3) * (v' 0 - v' 3) - (v' 0 + v' 3) * (v 0 - v 3)) / 4 ∧
    look x (turned (P α ε) (fun v => om' α ε (X v)) v v' 0 1) = -((v 1 * (v' 0 + v' 3) - v' 1 * (v 0 + v 3)) / 2) +
      ε * (α - 2) * (v 1 * (v' 0 - v' 3) - v' 1 * (v 0 - v 3)) - Complex.I / 2 * (v 2 * (v' 0 + v' 3) - v' 2 * (v 0 + v 3) +
        ε * (v 2 * (v' 0 - v' 3) - v' 2 * (v 0 - v 3))) ∧
    look x (turned (P α ε) (fun v => om' α ε (X v)) v v' 1 0) = -((v 1 * (v' 0 - v' 3) - v' 1 * (v 0 - v 3)) / 2) +
      Complex.I / 2 * (v 2 * (v' 0 - v' 3) - v' 2 * (v 0 - v 3)) := by
  obtain ⟨a0, a1, a2, a3⟩ := P_X_at α ε h v v'
  obtain ⟨b0, b1, b2, b3⟩ := P_X_at α ε h v' v
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := om_at α ε h v
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := om_at α ε h v'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [turned, P_om', map_add, map_sub, map_mul, c4, c5, d4, d5] <;>
    simp only [om', map_add, map_sub, map_neg, map_mul, look_num, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, d0, d1] <;> ring

theorem six_numbers {x : Place} (h : x.G = 1) (v v' : Fin 4 → ℝ) :
    look x (W α ε v v' 0 1) = (-(v 0 * v' 1 - v 1 * v' 0) + (2 - α) * ε * (κ v' * v 1 - κ v * v' 1) : ℝ) ∧
    look x (W α ε v v' 0 2) = (-(v 0 * v' 2 - v 2 * v' 0) + ε / 2 * (κ v' * v 2 - κ v * v' 2) : ℝ) ∧
    look x (W α ε v v' 0 3) = (-(v 0 * v' 3 - v 3 * v' 0) : ℝ) ∧
    look x (W α ε v v' 1 2) = (-(v 1 * v' 2 - v 2 * v' 1) : ℝ) ∧
    look x (W α ε v v' 1 3) = (-(v 1 * v' 3 - v 3 * v' 1) - (2 - α) * ε * (κ v' * v 1 - κ v * v' 1) : ℝ) ∧
    look x (W α ε v v' 2 3) = (-(v 2 * v' 3 - v 3 * v' 2) - ε / 2 * (κ v' * v 2 - κ v * v' 2) : ℝ) := by
  obtain ⟨a0, a1, a2⟩ := turned_at α ε h v v'
  obtain ⟨b0, b1, b2⟩ := turned'_at α ε h v v'
  have u0 : look x (u 0 0) = 1 := by simp [h]
  have u1 : look x (u 0 1) = 0 := by simp [h]
  have u2 : look x (u 1 0) = 0 := by simp [h]
  have u3 : look x (u 1 1) = 1 := by simp [h]
  have w0 : look x (w 0 0) = 1 := by simp [h]
  have w1 : look x (w 0 1) = 0 := by simp [h]
  have w2 : look x (w 1 0) = 0 := by simp [h]
  have w3 : look x (w 1 1) = 1 := by simp [h]
  have I2 := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [W, amounts, cell, map_add, map_sub, map_neg, map_mul, look_num, a0, a1, a2, b0, b1, b2, u0, u1, u2, u3, w0, w1,
      w2, w3, κ, zero_mul, mul_zero, mul_one, one_mul, add_zero, sub_zero] <;> push_cast
  · ring
  · linear_combination ((v 0 * v' 2 - v' 0 * v 2) + ε / 2 * ((v 0 - v 3) * v' 2 - (v' 0 - v' 3) * v 2) : ℂ) * I2
  · ring
  · linear_combination (v 1 * v' 2 - v' 1 * v 2 : ℂ) * I2
  · ring
  · linear_combination ((v 2 * v' 3 - v' 2 * v 3) + ε / 2 * ((v' 0 - v' 3) * v 2 - (v 0 - v 3) * v' 2) : ℂ) * I2

/-- The profile of the wave. -/
noncomputable def side (a c : Fin 4) : ℝ := if a = c then ![0, (2 - α) * ε, ε / 2, 0] a else 0

/-- The direction of the wave. -/
def along : Fin 4 → ℝ := ![1, 0, 0, 1]

theorem numbers_at {x : Place} (h : x.G = 1) (i j a c : Fin 4) : look x (r α ε i j a c) =
    ((-1 * (g i a * g j c - g i c * g j a) + bump (Timeless.low along) (side α ε) i j a c : ℝ) : ℂ) := by
  have flip : ∀ a c, look x (r α ε i j a c) = - look x (r α ε i j c a) := fun a c => by
    rw [(curved α ε).last, map_neg]
  have flip' : ∀ a c, -1 * (g i a * g j c - g i c * g j a) + bump (Timeless.low along) (side α ε) i j a c =
      -(-1 * (g i c * g j a - g i a * g j c) + bump (Timeless.low along) (side α ε) i j c a) := fun a c => by
    unfold bump; ring
  -- it is enough to look at the six pairs
  suffices six : ∀ a c, a < c → look x (r α ε i j a c) =
      ((-1 * (g i a * g j c - g i c * g j a) + bump (Timeless.low along) (side α ε) i j a c : ℝ) : ℂ) by
    rcases lt_trichotomy a c with l | l | l
    · exact six a c l
    · subst l
      have e := flip a a
      have e' : -1 * (g i a * g j a - g i a * g j a) + bump (Timeless.low along) (side α ε) i j a a = 0 := by unfold bump; ring
      rw [e', Complex.ofReal_zero]
      linear_combination (1 / 2 : ℂ) * e
    · rw [flip, flip', six c a l, Complex.ofReal_neg]
  intro a c l
  obtain ⟨w01, w02, w03, w12, w13, w23⟩ := six_numbers α ε h (Pi.single i 1) (Pi.single j 1)
  have s : ∀ k, look x (sg Fun signs k) = (Light.sign 3 k : ℂ) := fun k => AlgHom.commutes _ _
  have s0 : Light.sign 3 0 = 1 := rfl
  have s1 : Light.sign 3 1 = -1 := rfl
  have s2 : Light.sign 3 2 = -1 := rfl
  have s3 : Light.sign 3 3 = -1 := rfl
  unfold r
  rw [map_mul, map_mul, s, s, ← Complex.ofReal_mul]
  have gs : ∀ i k, g i k = Light.sign 3 k * (Pi.single i 1 : Fin 4 → ℝ) k := fun i k => by
    unfold g d; rw [e_sign, Pi.single_apply]; rfl
  have ls : ∀ i, Timeless.low along i = κ (Pi.single i 1) := fun i => by
    unfold Timeless.low κ along; fin_cases i <;> simp [s0, s1, s2, s3]
  have ss : ∀ i k, side α ε i k = ![0, (2 - α) * ε, ε / 2, 0] k * (Pi.single i 1 : Fin 4 → ℝ) k := fun i k => by
    unfold side; rw [Pi.single_apply]
    by_cases e : i = k
    · rw [if_pos e, if_pos e.symm, e, mul_one]
    · rw [if_neg e, if_neg (Ne.symm e), mul_zero]
  have k0 : κ (Pi.single 0 1) = 1 := by simp [κ]
  have k1 : κ (Pi.single 1 1) = 0 := by simp [κ]
  have k2 : κ (Pi.single 2 1) = 0 := by simp [κ]
  have k3 : κ (Pi.single 3 1) = -1 := by simp [κ]
  fin_cases a <;> fin_cases c <;> first | exact absurd l (by decide) | skip
  · refine (congrArg _ w01).trans ?_
    rw [← Complex.ofReal_mul]; congr 1
    simp only [gs, bump, ss, ls]
    simp [s0, s1, k0, k1]; ring
  · refine (congrArg _ w02).trans ?_
    rw [← Complex.ofReal_mul]; congr 1
    simp only [gs, bump, ss, ls]
    simp [s0, s2, k0, k2]; ring
  · refine (congrArg _ w03).trans ?_
    rw [← Complex.ofReal_mul]; congr 1
    simp only [gs, bump, ss, ls]
    simp [s0, s3, k0, k3]; ring
  · refine (congrArg _ w12).trans ?_
    rw [← Complex.ofReal_mul]; congr 1
    simp only [gs, bump, ss, ls]
    simp [s1, s2, k1, k2]
  · refine (congrArg _ w13).trans ?_
    rw [← Complex.ofReal_mul]; congr 1
    simp only [gs, bump, ss, ls]
    simp [s1, s3, k1, k3]; ring
  · refine (congrArg _ w23).trans ?_
    rw [← Complex.ofReal_mul]; congr 1
    simp only [gs, bump, ss, ls]
    simp [s2, s3, k2, k3]; ring

/-- Ricci's numbers. The wave adds radiation in the amount (α - 5/2) ε. -/
theorem ricci_at {x : Place} (h : x.G = 1) (j c : Fin 4) : look x (ricci signs (r α ε) j c) =
    ((3 * -1 * g j c + (α - 5 / 2) * ε * (Timeless.low along j * Timeless.low along c) : ℝ) : ℂ) := by
  have null : form along along = 0 := by rw [form_four]; simp [along]
  have symm : ∀ a c, side α ε a c = side α ε c a := fun a c => by
    unfold side
    by_cases e : a = c
    · rw [e]
    · rw [if_neg e, if_neg (Ne.symm e)]
  have across : ∀ a, ∑ c, along c * side α ε a c = 0 := fun a => by
    rw [Fin.sum_univ_four]
    fin_cases a <;> simp [side, along]
  have trace : ∑ i, Light.sign 3 i * side α ε i i = (α - 5 / 2) * ε := by
    have s0 : Light.sign 3 0 = 1 := rfl
    have s1 : Light.sign 3 1 = -1 := rfl
    have s2 : Light.sign 3 2 = -1 := rfl
    have s3 : Light.sign 3 3 = -1 := rfl
    rw [Fin.sum_univ_four, s0, s1, s2, s3]
    simp [side]; ring
  rw [← trace, ← ricci_wave null symm across]
  unfold ricci
  rw [map_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, show look x (sg Fun signs i) = (Light.sign 3 i : ℂ) from AlgHom.commutes _ _, numbers_at α ε h, Complex.ofReal_mul]

/-- Every place and time has a reading in the frame of the wave. -/
theorem frame (y : Fin 5 → ℝ) (pos : 0 < y 1) : ∃ x : Place, x.z = y ∧ x.G = 1 :=
  ⟨⟨y, 1, by simp, fun i hi => by rw [mem_singleton.mp hi]; exact pos⟩, rfl, rfl⟩

/-- **A broken symmetry with a timeless state.** There is a universe of clocks
    and the smallest pair in which the commutators are not those of the
    symmetric pattern, the difference is a wave at the speed of light, the
    curvature obeys Einstein's equations for empty spacetime, and a state
    obeys all timeless constraints. The excitation is found in each part with
    a probability that is not zero. -/
theorem wave_exists : ∃ (p : Fin 4 → Derivation ℂ Fun Fun) (l : Fin 4 → Fin 4 → Derivation ℂ Fun Fun)
    (r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fun) (ψ : Fin 2 ⊕ Fin 2 → Fun),
    Conjugate bar p l ∧ Curved signs p l r ∧ Obeys (-1) p l ψ ∧
    (∀ x, (∃ a, look x (ψ (.inl a)) ≠ 0) ∧ ∃ b, look x (ψ (.inr b)) ≠ 0) ∧
    ∀ x : Place, x.G = 1 → (∀ j c, look x (ricci signs r j c) = ((3 * -1 * g j c : ℝ) : ℂ)) ∧
      look x (r 0 1 0 1) ≠ ((-1 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) : ℝ) : ℂ) := by
  refine ⟨p (5 / 2) 1, l, r (5 / 2) 1, ψ, conjugate _ _, curved _ _, obeys _ _, both, fun x h => ⟨fun j c => ?_, ?_⟩⟩
  · rw [ricci_at _ _ h]; norm_num
  · rw [numbers_at _ _ h]
    refine fun e => ?_
    have e := Complex.ofReal_injective e
    have : bump (Timeless.low along) (side (5 / 2) 1) 0 1 0 1 = 0 := by linarith
    have s0 : Light.sign 3 0 = 1 := rfl
    simp [bump, Timeless.low, along, side, s0] at this
    norm_num at this

#print axioms six_numbers
#print axioms numbers_at
#print axioms ricci_at
#print axioms wave_exists
end Seen
