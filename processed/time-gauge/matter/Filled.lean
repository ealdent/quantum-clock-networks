import Cosmos
import Energy
import Frozen

/- The expanding universe is filled with matter. Einstein's equations hold in
   it, and all ten constraints together would stop everything. -/
namespace Filled
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle Frame Expand Cosmos
open Light hiding ray

variable (k m : ℝ)

theorem form_d (i j : Fin 4) : form (Pi.single i 1) (Pi.single j 1) = d (Light.sign 3) i j := by
  rw [form_single, Pi.single_apply]; unfold d δ; rfl

/-- How the time of the universe turns, seen from the clocks. -/
theorem p_T (i j : Fin 4) : p k m i (T j) = H * (D i j - T i * T j) := by
  have e := inner (Pi.single i 1) (Pi.single j 1)
  have n : (D i j : Fun) = num (1 / 2) * num (2 * form (Pi.single i 1) (Pi.single j 1) : ℝ) := look_ext fun x => by
    rw [map_mul, look_num, look_num, form_d]
    show algebraMap ℂ ℂ (d signs i j) = _
    rw [signs_d]; push_cast
    show ((d (Light.sign 3) i j : ℝ) : ℂ) = _
    ring
  rw [n, ← e]
  unfold p T
  rw [P_now]
  refine look_ext fun x => ?_
  simp only [P_X, om, om', now, along, map_add, map_sub, map_neg, map_mul, look_num, look_z]
  ring1

theorem p_H (i : Fin 4) : p k m i H = -(num k * (H * H) * T i) := P_z k m _ 1
theorem p_φ (i : Fin 4) : p k m i (z 0) = H * T i := P_z k m _ 0

/-- The time of the universe has length one. -/
theorem T_T : ∑ i, sg Fun signs i * (T i * T i) = 1 := by
  have a := whole 0 0
  have b := whole 1 1
  simp only [if_true] at a b
  have h : ∑ i, sg Fun signs i * (T i * T i) = num (1 / 2) * (∑ i, sg Fun signs i * (T i * X (Pi.single i 1) 0 0) +
      ∑ i, sg Fun signs i * (T i * X (Pi.single i 1) 1 1)) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => rw [show T i * T i = T i * now (X (Pi.single i 1)) from rfl]
    unfold now; ring
  rw [h, a, b]
  exact look_ext fun x => by simp only [map_mul, map_add, map_one, look_num]; norm_num

/-- The matter. Its number φ grows with time at the rate H, and its energy at
    rest is u = c H². -/
theorem matter (c : ℝ) : Energy.Matter (p k m) l (z 0) (num c * (H * H)) (-(num (2 * k * c : ℝ) * (H * H))) where
  still i j := L_z _ _
  slope a := by
    rw [Derivation.leibniz, D_num, Derivation.leibniz, p_H, p_φ]
    simp only [smul_eq_mul, mul_zero, add_zero]
    refine look_ext fun x => ?_
    simp only [map_mul, map_neg, map_add, look_num]
    push_cast; ring

/-- **The matter obeys its equation of motion.** -/
theorem motion {c : ℝ} (hc : 2 * k * c = 3 - k) :
    Energy.box signs (p k m) (z 0) + -(num (2 * k * c : ℝ) * (H * H)) = 0 := by
  have h : ∀ i, sg Fun signs i * p k m i (p k m i (z 0)) =
      H * H * (sg Fun signs i * D i i) - (1 + num k) * (H * H) * (sg Fun signs i * (T i * T i)) := fun i => by
    rw [p_φ, Derivation.leibniz, p_H, p_T]; simp only [smul_eq_mul]; ring
  have e : ∀ i, sg Fun signs i * D i i = 1 := fun i => by rw [D_eq, if_pos rfl, Cosmos.sq]
  unfold Energy.box
  simp only [h, sum_sub_distrib, ← mul_sum, e, T_T, sum_const, card_univ, Fintype.card_fin, hc]
  refine look_ext fun x => ?_
  simp only [map_add, map_sub, map_neg, map_mul, map_one, map_zero, map_ofNat, look_num, nsmul_eq_mul, Nat.cast_ofNat]
  push_cast; ring

/-- Ricci's numbers of this universe. -/
theorem ricci_is (j c : Fin 4) : ricci signs (r k) j c = num (3 - k : ℝ) * (H * H) * D j c - num (2 * k : ℝ) * (H * H) * (T j * T c) := by
  have pick : ∀ (f : Fin 4 → Fun) j, ∑ i, sg Fun signs i * (D i j * f i) = f j := fun f j => by
    rw [sum_eq_single j (fun i _ h => by rw [D_eq, if_neg h]; ring) (by simp), D_eq, if_pos rfl]
    linear_combination f j * Cosmos.sq j
  have e : ∀ i, sg Fun signs i * D i i = 1 := fun i => by rw [D_eq, if_pos rfl, Cosmos.sq]
  have sym : ∀ a b, D a b = D b a := fun a b => by
    by_cases h : a = b
    · rw [h]
    · rw [D_eq, D_eq, if_neg h, if_neg (Ne.symm h)]
  have h : ∀ i, sg Fun signs i * r k i j i c = H * H * (D j c * (sg Fun signs i * D i i)) - H * H * (sg Fun signs i * (D i j * D i c)) -
      num k * (H * H) * (D j c * (sg Fun signs i * (T i * T i)) - T c * (sg Fun signs i * (D i j * T i)) -
        T j * (sg Fun signs i * (D i c * T i)) + T j * T c * (sg Fun signs i * D i i)) := fun i => by
    unfold r; rw [sym j i]; ring
  unfold ricci
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, e, T_T, pick, sum_const, card_univ, Fintype.card_fin]
  refine look_ext fun x => ?_
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, look_num, nsmul_eq_mul, Nat.cast_ofNat]
  push_cast; ring

/-- **Einstein's equations hold.** Einstein's numbers are those of the energy
    and the momentum of the matter, times the constant -2k, with no
    cosmological term. In the units used here the constant stands for -8πG. -/
theorem einstein_is {c : ℝ} (hc : 2 * k * c = 3 - k) (a b : Fin 4) :
    einstein signs (r k) a b = num (-(2 * k) : ℝ) * Energy.flow signs (p k m) (z 0) (num c * (H * H)) a b := by
  have e : ∀ i, sg Fun signs i * D i i = 1 := fun i => by rw [D_eq, if_pos rfl, Cosmos.sq]
  have tot : total signs (r k) = num (12 - 6 * k : ℝ) * (H * H) := by
    unfold total
    have h : ∀ j, sg Fun signs j * ricci signs (r k) j j = num (3 - k : ℝ) * (H * H) * (sg Fun signs j * D j j) -
        num (2 * k : ℝ) * (H * H) * (sg Fun signs j * (T j * T j)) := fun j => by rw [ricci_is]; ring
    simp only [h, sum_sub_distrib, ← mul_sum, e, T_T, sum_const, card_univ, Fintype.card_fin]
    refine look_ext fun x => ?_
    simp only [map_sub, map_mul, map_one, map_ofNat, look_num, nsmul_eq_mul, Nat.cast_ofNat]
    push_cast; ring
  have kin : ∑ i, sg Fun signs i * (p k m i (z 0) * p k m i (z 0)) = H * H := by
    have : ∀ i, sg Fun signs i * (p k m i (z 0) * p k m i (z 0)) = H * H * (sg Fun signs i * (T i * T i)) := fun i => by
      rw [p_φ]; ring
    simp only [this, ← mul_sum, T_T, mul_one]
  unfold einstein Energy.flow
  rw [tot, kin, ricci_is, p_φ, p_φ]
  have cc : (2 * k * c : ℂ) = 3 - k := by exact_mod_cast hc
  refine look_ext fun x => ?_
  have dd : look x (D a b) = d signs a b := AlgHom.commutes _ _
  simp only [map_sub, map_mul, look_num, look_z, dd, num_eq]
  push_cast
  linear_combination (d signs a b * (x.z 1 * x.z 1)) * cc

/-! ## All ten constraints together -/

/-- The reading x at another rate of expansion. -/
noncomputable def later (x : Place) (t : ℝ) : Place where
  z i := if i = 1 then x.z 1 * Real.exp t else x.z i
  G := x.G
  det := x.det
  pos i hi := by
    split_ifs with h
    · exact mul_pos (growing x) (Real.exp_pos t)
    · exact x.pos i hi

theorem later_cont (x : Place) (b : Fun) : Continuous fun t => look (later x t) b := by
  induction b using Fn.ind with
  | num c => simp only [AlgHom.commutes]; exact continuous_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul a v ha =>
    simp only [map_mul, look_co]
    refine ha.mul ?_
    rcases v with i | v | v
    · show Continuous fun t : ℝ => (((if i = 1 then x.z 1 * Real.exp t else x.z i : ℝ)) : ℂ)
      by_cases h : i = 1
      · simp only [if_pos h]
        exact Complex.continuous_ofReal.comp ((continuous_const (y := x.z 1)).mul Real.continuous_exp)
      · simp only [if_neg h]; exact continuous_const
    · exact continuous_const (y := x.G v.1 v.2)
    · exact continuous_const (y := star (x.G v.1 v.2))

/-- A function is zero if it is zero except at one rate of expansion. -/
theorem not_zero {c : ℝ} {Λ : ℂ} (h : c ≠ 0 ∨ Λ ≠ 0) {b : Fun} (e : (num c * (H * H) - num Λ) * b = 0) : b = 0 := look_ext fun x => by
  rw [map_zero]
  by_contra ne
  have zero : later x 0 = x := by
    obtain ⟨z, G, det, pos⟩ := x
    simp only [later, Reading.mk.injEq, and_true]
    funext i; split_ifs with h
    · rw [h]; simp
    · rfl
  have near : ∀ᶠ t in nhds (0 : ℝ), look (later x t) b ≠ 0 :=
    (later_cont x b).continuousAt.eventually_ne (by rwa [zero])
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp near
  have val : ∀ t, |t| < δ → (c : ℂ) * ((x.z 1 * Real.exp t : ℝ) * (x.z 1 * Real.exp t : ℝ)) = Λ := fun t ht => by
    have := congrArg (look (later x t)) e
    rw [map_mul, map_zero] at this
    have := (mul_eq_zero.mp this).resolve_right (hδ (by simpa using ht))
    simp only [map_sub, map_mul, look_num, look_z] at this
    exact sub_eq_zero.mp this
  have v0 := val 0 (by simpa using δ0)
  have v1 := val (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  have z1 : (x.z 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (growing x).ne'
  have big : Real.exp (δ / 2) * Real.exp (δ / 2) ≠ 1 := by
    have : 1 < Real.exp (δ / 2) := Real.one_lt_exp_iff.mpr (by linarith)
    nlinarith
  have big' : (Real.exp (δ / 2) : ℂ) * Real.exp (δ / 2) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast big
  have c0 : (c : ℂ) = 0 := by
    have : (c : ℂ) * ((x.z 1 * x.z 1) * ((Real.exp (δ / 2) : ℂ) * Real.exp (δ / 2) - 1)) = 0 := by
      push_cast at v0 v1 ⊢
      simp only [Complex.exp_zero] at v0
      linear_combination v1 - v0
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (mul_ne_zero z1 z1) big')
  rcases h with h | h
  · exact h (by exact_mod_cast c0)
  · exact h (by rw [← v0, c0, zero_mul])

/-- The curvature of this universe leaves nothing symmetric. The one exception
    is a universe that grows in proportion to time, with Λ = 0. -/
theorem generic {Λ : ℂ} (h : k ≠ 1 ∨ Λ ≠ 0) : Frozen.Generic Λ signs (r k) := fun y anti eq => by
  let E : Fin 4 → Fun := fun j => ∑ a, sg Fun signs a * T a * y a j
  have half := two (K := ℂ) (B := Fun)
  rw [num_eq] at half
  have key : ∀ i j, (H * H - num Λ) * y i j = num k * (H * H) * (T i * E j - T j * E i) := fun i j => by
    have h0 := planes anti (D i) j
    have h1 := planes anti T j
    have h2 := planes anti T i
    have pick : ∑ a, sg Fun signs a * D i a * y a j = y i j := by
      rw [sum_eq_single i (fun a _ h => by rw [D_eq, if_neg (Ne.symm h)]; ring) (by simp), D_eq, if_pos rfl, Cosmos.sq, one_mul]
    rw [pick] at h0
    have e : ∀ a c, sg Fun signs a * sg Fun signs c * r k i j a c * y a c =
        H * H * (sg Fun signs a * sg Fun signs c * (D i a * D j c - D i c * D j a) * y a c) -
          num k * (H * H) * (T i * (sg Fun signs a * sg Fun signs c * (T a * D j c - T c * D j a) * y a c) -
            T j * (sg Fun signs a * sg Fun signs c * (T a * D i c - T c * D i a) * y a c)) := fun a c => by
      unfold r; ring
    have q := eq i j
    simp only [e, sum_sub_distrib, ← mul_sum] at q
    rw [h0, h1, h2, num_eq, num_eq] at q
    linear_combination q - (H * H * y i j - num k * (H * H) * (T i * E j - T j * E i)) * half
  have cross : ∑ i, sg Fun signs i * (T i * E i) = 0 := by
    have : ∑ i, sg Fun signs i * (T i * E i) = - ∑ i, sg Fun signs i * (T i * E i) := by
      simp only [E, mul_sum]
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [anti i j]; ring
    exact twice ℂ (by linear_combination this)
  have e0 : ∀ j, E j = 0 := fun j => by
    refine not_zero (c := 1 - k) (Λ := Λ) (h.imp (fun h => sub_ne_zero.mpr (Ne.symm h)) id) ?_
    have s : (H * H - num Λ) * E j = num k * (H * H) * (E j * ∑ i, sg Fun signs i * (T i * T i) -
        T j * ∑ i, sg Fun signs i * (T i * E i)) := by
      have : (H * H - num Λ) * E j = ∑ i, sg Fun signs i * T i * ((H * H - num Λ) * y i j) := by
        simp only [E, mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [this]
      simp only [key, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [T_T, cross] at s
    have n : (num (1 - k : ℝ) : Fun) = 1 - num k := look_ext fun x => by rw [look_num, map_sub, map_one, look_num]; push_cast; ring
    rw [n]; linear_combination s
  intro i j
  refine not_zero (c := 1) (Λ := Λ) (Or.inl one_ne_zero) ?_
  have n : (num (1 : ℝ) : Fun) = 1 := look_ext fun x => by rw [look_num, map_one, Complex.ofReal_one]
  rw [n, one_mul, key, e0, e0]; ring

/-- **All ten constraints stop this universe.** Take any quantum system and any
    interactions with the pattern of a symmetric spacetime, the same at each
    reading. If all ten constraints hold, nothing in the system depends on
    what the clocks read. -/
theorem stopped {V : Type*} [AddCommGroup V] [Module ℂ V] {Λ : ℂ} (h : k ≠ 1 ∨ Λ ≠ 0) {Q : Fin 4 → V →ₗ[ℂ] V}
    {J : Fin 4 → Fin 4 → V →ₗ[ℂ] V} {ψ : V →ₗ[ℂ] Fun} (O : Frozen.Timeless Λ (p k m) l Q J ψ) (v : V) :
    (∀ i, p k m i (ψ v) = 0) ∧ ∀ i j, l i j (ψ v) = 0 :=
  Frozen.frozen (curved k m) O (generic k h) (fun i => ⟨if i = 0 then 1 else 0, by fin_cases i <;> simp⟩) v

#print axioms p_T
#print axioms T_T
#print axioms matter
#print axioms motion
#print axioms ricci_is
#print axioms einstein_is
#print axioms generic
#print axioms stopped
end Filled
