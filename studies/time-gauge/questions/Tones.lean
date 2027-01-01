import Enough
import Kasner
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/- An example for which only numbers commute with what the questions do to the rest: `c i = u i + v`, where the states `u i` and `v` have energies all of whose differences are different. -/
namespace Tones
open Matrix Kasner Enough

/-- The two-parameter oscillation with the frequencies `x` and `y`. -/
noncomputable def wave (x y : ℝ) : Multiplicative (ℝ × ℝ) →* ℂ where
  toFun g := phase (g.toAdd.1 * x + g.toAdd.2 * y)
  map_one' := by show phase (0 * x + 0 * y) = 1; rw [zero_mul, zero_mul, add_zero, phase_zero]
  map_mul' a b := by
    rw [← phase_add]
    show phase ((a.toAdd.1 + b.toAdd.1) * x + (a.toAdd.2 + b.toAdd.2) * y) = _
    congr 1; ring

theorem phase_ne {x y : ℝ} (h : ∀ s : ℝ, phase (s * x) = phase (s * y)) : x = y := by
  by_contra n
  have d : x - y ≠ 0 := sub_ne_zero.mpr n
  have a := h (Real.pi / (x - y))
  have b : phase (Real.pi / (x - y) * x) = phase Real.pi * phase (Real.pi / (x - y) * y) := by
    rw [← phase_add]; congr 1; field_simp; ring
  have c : phase Real.pi = -1 := by
    unfold phase; rw [neg_mul, mul_comm, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [b, c] at a
  have p : phase (Real.pi / (x - y) * y) ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
  apply p
  linear_combination -a / 2

theorem wave_ne {x y x' y' : ℝ} (h : wave x y = wave x' y') : x = x' ∧ y = y' := by
  constructor
  · refine phase_ne fun s => ?_
    have := DFunLike.congr_fun h (Multiplicative.ofAdd (s, 0))
    change phase (s * x + 0 * y) = phase (s * x' + 0 * y') at this
    simpa using this
  · refine phase_ne fun s => ?_
    have := DFunLike.congr_fun h (Multiplicative.ofAdd (0, s))
    change phase (0 * x + s * y) = phase (0 * x' + s * y') at this
    simpa using this

/-- A sum of oscillations that is always zero has no part with a frequency that occurs once. -/
theorem alone {N : Type*} [Fintype N] (x y : N → ℝ) (z : N → ℂ) (h : ∀ s t : ℝ, ∑ n, z n * phase (s * x n + t * y n) = 0) {n₀ : N} (one : ∀ n, x n = x n₀ → y n = y n₀ → n = n₀) : z n₀ = 0 := by
  classical
  let χ : N → (Multiplicative (ℝ × ℝ) →* ℂ) := fun n => wave (x n) (y n)
  have li := linearIndependent_iff'.mp (linearIndependent_monoidHom (Multiplicative (ℝ × ℝ)) ℂ) (Finset.univ.image χ) (fun g => ∑ n with χ n = g, z n) (by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_mul]
    rw [← h g.toAdd.1 g.toAdd.2, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image χ) (g := χ) (fun n _ => Finset.mem_image_of_mem _ (Finset.mem_univ n))]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun n hn => ?_
    rw [← (Finset.mem_filter.mp hn).2]; rfl) (χ n₀) (Finset.mem_image_of_mem _ (Finset.mem_univ n₀))
  beta_reduce at li
  rwa [show (Finset.univ.filter fun n => χ n = χ n₀) = {n₀} from ?_, Finset.sum_singleton] at li
  ext n
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun e => by obtain ⟨a, b⟩ := wave_ne e; exact one n a b, fun e => by rw [e]⟩

/-- All differences are different. -/
def Apart {N : Type*} (l : N → ℝ) : Prop := ∀ a b a' b', a ≠ b → l a' - l b' = l a - l b → a' = a ∧ b' = b

theorem three {a b c d : ℕ} (h : 3 ^ a + 3 ^ d = 3 ^ c + 3 ^ b) (ab : a ≠ b) : a = c ∧ b = d := by
  have top : ∀ {a b c d : ℕ}, d ≤ a → b ≤ c → 3 ^ a + 3 ^ d = 3 ^ c + 3 ^ b → a = c := fun {a b c d} da bc h => by
    have p1 : 3 ^ d ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) da
    have p2 : 3 ^ b ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) bc
    have q1 : 0 < 3 ^ d := by positivity
    have q2 : 0 < 3 ^ b := by positivity
    rcases lt_trichotomy a c with l | e | l
    · have : 3 ^ (a + 1) ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) l
      rw [pow_succ] at this; omega
    · exact e
    · have : 3 ^ (c + 1) ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) l
      rw [pow_succ] at this; omega
  have inj : ∀ {x y : ℕ}, 3 ^ x = 3 ^ y → x = y := fun h => Nat.pow_right_injective (le_refl _ |>.trans (by norm_num : 2 ≤ 3)) h
  rcases le_total d a with da | da <;> rcases le_total b c with bc | bc
  · have e := top da bc h
    subst e
    exact ⟨rfl, (inj (by omega : 3 ^ d = 3 ^ b)).symm⟩
  · have e := top da bc (by omega)
    exact absurd e ab
  · have e := top da bc (by omega : 3 ^ d + 3 ^ a = 3 ^ c + 3 ^ b)
    subst e
    exact absurd (inj (by omega : 3 ^ a = 3 ^ b)) ab
  · have e := top da bc (by omega : 3 ^ d + 3 ^ a = 3 ^ b + 3 ^ c)
    subst e
    exact ⟨inj (by omega), rfl⟩

/-- Powers of three are an example. -/
theorem powers {N : Type*} (e : N → ℕ) (inj : Function.Injective e) : Apart fun n => (3 : ℝ) ^ e n := fun a b a' b' ab h => by
  have h' : 3 ^ e a + 3 ^ e b' = 3 ^ e a' + 3 ^ e b := by
    have : (3 : ℝ) ^ e a + 3 ^ e b' = 3 ^ e a' + 3 ^ e b := by linarith
    exact_mod_cast this
  obtain ⟨x, y⟩ := three h' fun e => ab (inj e)
  exact ⟨(inj x).symm, (inj y).symm⟩

variable {k : ℕ}

/-- The parts of the states `c i` along `u a` and along `v`. -/
def part (a : Option (Fin (k + 2))) (i : Fin (k + 2)) : ℂ := match a with
  | none => 1
  | some b => if i = b then 1 else 0

/-- The products of the states `c i` at the reading `0` with those at the reading `s`, if `u a` and `v` have the energies `l`. -/
noncomputable def model (l : Option (Fin (k + 2)) → ℝ) (s : ℝ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := ∑ a, phase (s * l a) • vecMulVec (part a) (part a)

theorem model_at (l : Option (Fin (k + 2)) → ℝ) (s : ℝ) (i j : Fin (k + 2)) : model l s i j = (if i = j then phase (s * l (some i)) else 0) + phase (s * l none) := by
  unfold model
  rw [Matrix.sum_apply, Fintype.sum_option, add_comm]
  simp only [smul_apply, vecMulVec_apply, part, smul_eq_mul, mul_one]
  congr 1
  rw [Finset.sum_eq_single i (fun b _ h => by rw [if_neg (Ne.symm h), zero_mul, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_mul]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm, mul_one]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

theorem inverse (l : Option (Fin (k + 2)) → ℝ) : ∃ δ : ℂ, δ ≠ 0 ∧ ∀ i j, (model l 0).adjugate i j = δ * ((if i = j then (k : ℂ) + 3 else 0) - 1) := by
  let R : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := of fun i j => (if i = j then (k : ℂ) + 3 else 0) - 1
  have n : (k : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : k + 3 ≠ 0)
  have GR : model l 0 * R = ((k : ℂ) + 3) • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) := by
    ext i j
    rw [mul_apply, smul_apply, one_apply]
    simp only [model_at, R, of_apply, zero_mul, phase_zero, add_mul, mul_sub, one_mul, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, mul_ite, mul_zero]
    push_cast
    split_ifs <;> ring
  have d : (model l 0).det ≠ 0 := fun h => by
    have := congrArg det GR
    rw [det_mul, h, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ n this.symm
  refine ⟨(model l 0).det / ((k : ℂ) + 3), div_ne_zero d n, fun i j => ?_⟩
  have a : (model l 0).adjugate * (model l 0 * R) = (model l 0).det • R := by rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul]
  rw [GR, mul_smul_comm, mul_one] at a
  have b := congrFun (congrFun a i) j
  simp only [smul_apply, smul_eq_mul, R, of_apply] at b
  rw [div_mul_eq_mul_div, eq_div_iff n, ← b, mul_comm]

/-- The products that matter. -/
theorem corners (l : Option (Fin (k + 2)) → ℝ) : ∃ δ : ℂ, δ ≠ 0 ∧ (model l 0).adjugate *ᵥ part none = (fun _ => δ) ∧ (∀ b, part none ⬝ᵥ (model l 0).adjugate *ᵥ part (some b) = δ) ∧
    ∀ b d, b ≠ d → part (some b) ⬝ᵥ (model l 0).adjugate *ᵥ part (some d) = -δ := by
  obtain ⟨δ, δ0, hδ⟩ := inverse l
  refine ⟨δ, δ0, funext fun i => ?_, fun b => ?_, fun b d hb => ?_⟩
  · simp only [mulVec, dotProduct, part, hδ, mul_one, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · simp only [mulVec, dotProduct, part, hδ, mul_one, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · simp only [mulVec, dotProduct, part, hδ, mul_one, mul_ite, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [if_neg hb]; ring

/-- What the questions do, taken apart into oscillations. -/
theorem parts (l : Option (Fin (k + 2)) → ℝ) (s t : ℝ) : done (model l) s t = ∑ n : Option (Fin (k + 2)) × Option (Fin (k + 2)) × Option (Fin (k + 2)), phase (s * (l n.1 - l n.2.1) + t * (l n.2.1 - l n.2.2)) •
    ((model l 0).adjugate * vecMulVec (part n.1) (part n.1) * ((model l 0).adjugate * vecMulVec (part n.2.1) (part n.2.1)) * ((model l 0).adjugate * vecMulVec (part n.2.2) (part n.2.2))) := by
  unfold done
  generalize (model l 0).adjugate = G
  have e : ∀ s, G * model l s = ∑ a, phase (s * l a) • (G * vecMulVec (part a) (part a)) := fun s => by
    unfold model; rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_smul_comm _ _ _
  rw [e, e, e, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← phase_add, ← phase_add]
  congr 2; ring

/-- Only numbers commute with all the matrices that have ones in one column and zeros elsewhere. -/
theorem only {W : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ} (com : ∀ d, W * vecMulVec (fun _ => 1) (part (some d)) = vecMulVec (fun _ => 1) (part (some d)) * W) (W0 : W 0 0 = 0) : W = 0 := by
  have key : ∀ d i j, (if j = d then ∑ x, W i x else 0) = W d j := fun d i j => by
    have z := congrFun (congrFun (com d) i) j
    rw [mul_apply, mul_apply] at z
    simp only [vecMulVec_apply, part, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at z
    rw [← z]
    split_ifs <;> simp
  have off : ∀ i j, i ≠ j → W i j = 0 := fun i j h => by rw [← key i i j, if_neg (Ne.symm h)]
  have all : ∀ i, W i i = 0 := fun i => by
    have a := key i 0 i
    have b := key 0 0 0
    rw [if_pos rfl] at a b
    rw [← a, b, W0]
  ext i j
  by_cases h : i = j
  · rw [h]; exact all j
  · exact off i j h

/-- **Only numbers commute.** -/
theorem good {l : Option (Fin (k + 2)) → ℝ} (h : Apart l) : Good 0 (model l) := by
  intro W com W0
  obtain ⟨δ, δ0, e₁, e₂, e₃⟩ := corners l
  refine only (fun d => ?_) W0
  obtain ⟨b, hb⟩ := exists_ne d
  set G := (model l 0).adjugate with hG
  let T : Option (Fin (k + 2)) × Option (Fin (k + 2)) × Option (Fin (k + 2)) → Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := fun n =>
    G * vecMulVec (part n.1) (part n.1) * (G * vecMulVec (part n.2.1) (part n.2.1)) * (G * vecMulVec (part n.2.2) (part n.2.2))
  have eT : T (none, some b, some d) = (-(δ * δ * δ)) • vecMulVec (fun _ => 1) (part (some d)) := by
    show G * vecMulVec (part none) (part none) * (G * vecMulVec (part (some b)) (part (some b))) * (G * vecMulVec (part (some d)) (part (some d))) = _
    rw [mul_vecMulVec G (part none), mul_vecMulVec G (part (some b)), mul_vecMulVec G (part (some d)), vecMulVec_mul_vecMulVec, e₁, e₂, vecMulVec_mul_vecMulVec, smul_dotProduct, e₃ b d hb]
    ext i j
    simp only [vecMulVec_apply, smul_apply, smul_eq_mul, Pi.smul_apply]; ring
  ext i j
  have z := alone (fun n : Option (Fin (k + 2)) × Option (Fin (k + 2)) × Option (Fin (k + 2)) => l n.1 - l n.2.1) (fun n => l n.2.1 - l n.2.2) (fun n => (W * T n - T n * W) i j) (fun s t => by
    have c := com s t
    rw [parts, Matrix.mul_sum, Matrix.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib] at c
    have c := congrFun (congrFun c i) j
    rw [Matrix.sum_apply] at c
    rw [show (0 : ℂ) = (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) i j from rfl, ← c]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_apply, smul_eq_mul, mul_comm]) (n₀ := (none, some b, some d)) (by
    rintro ⟨x, y, z⟩ h₁ h₂
    obtain ⟨rfl, rfl⟩ := h _ _ x y (by simp) h₁
    obtain ⟨-, rfl⟩ := h _ _ _ z (by simpa using hb) h₂
    rfl)
  have z : (W * T (none, some b, some d) - T (none, some b, some d) * W) i j = 0 := z
  rw [eT, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_apply, smul_eq_mul] at z
  have z := (mul_eq_zero.mp z).resolve_left (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero δ0 δ0) δ0))
  exact sub_eq_zero.mp z

#print axioms alone
#print axioms powers
#print axioms corners
#print axioms parts
#print axioms only
#print axioms good
end Tones
