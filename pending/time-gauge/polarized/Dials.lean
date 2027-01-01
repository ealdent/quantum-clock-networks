import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2

/- **A clock with a dial.** A clock with `K` energies at equal distances has a dial with `K` marks. After the time `y` it shows the mark `d` with a probability that depends on `d / K - y / P`, where `P` is the time for one turn. The probabilities add up to one. For many energies almost all of the probability is at the marks near to `y`. -/
namespace Dials
open Finset
open scoped ComplexConjugate

/-- One full turn for `x = 1`. -/
noncomputable def turn (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

theorem turn_add (x y : ℝ) : turn (x + y) = turn x * turn y := by
  rw [turn, turn, turn, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem turn_conj (x : ℝ) : conj (turn x) = turn (-x) := by
  rw [turn, turn, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem turn_norm (x : ℝ) : ‖turn x‖ = 1 := by
  rw [turn, show (2 * Real.pi * x * Complex.I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem turn_mul (k : ℕ) (x : ℝ) : turn (k * x) = turn x ^ k := by
  rw [turn, turn, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem turn_int (n : ℤ) : turn n = 1 := by
  rw [turn]
  exact Complex.exp_eq_one_iff.mpr ⟨n, by push_cast; ring⟩

/-- The amplitude of a mark. -/
noncomputable def hand (K : ℕ) (x : ℝ) : ℂ := (K : ℂ)⁻¹ * ∑ k : Fin K, turn (k * x)

/-- Sums over all marks of a dial. -/
theorem marks {K : ℕ} (K0 : 0 < K) (k k' : Fin K) : ∑ d : Fin K, turn (((k : ℝ) - k') * (d / K)) = if k = k' then (K : ℂ) else 0 := by
  have K1 : (K : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · subst h
    simp [turn]
  let w := turn (((k : ℝ) - k') / K)
  have e : ∀ d : Fin K, turn (((k : ℝ) - k') * (d / K)) = w ^ (d : ℕ) := fun d => by
    rw [← turn_mul]
    congr 1
    ring
  have full : w ^ K = 1 := by
    rw [← turn_mul, mul_div_cancel₀ _ K1]
    exact_mod_cast turn_int ((k : ℤ) - k')
  have ne : w - 1 ≠ 0 := fun h1 => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h1)
    have p : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have q : ((((k : ℝ) - k') / K : ℝ) : ℂ) = (n : ℝ) := by
      apply mul_right_cancel₀ p
      push_cast at hn ⊢
      linear_combination hn
    have r : (k : ℝ) - k' = n * K := by
      have := Complex.ofReal_injective q
      field_simp at this
      linarith
    have r' : (k : ℤ) - k' = n * K := by exact_mod_cast r
    have a := k.2
    have b := k'.2
    have n0 : n = 0 := by
      by_contra n0
      rcases lt_or_gt_of_ne n0 with l | l
      · have : n * K ≤ -1 * K := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        omega
      · have : 1 * (K : ℤ) ≤ n * K := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        omega
    rw [n0, zero_mul] at r'
    exact h (Fin.ext (by omega))
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun d => w ^ d) K]
  have g := geom_sum_mul w K
  rw [full, sub_self] at g
  exact (mul_eq_zero.mp g).resolve_right ne

/-- **The probabilities of all marks add up to one.** -/
theorem hand_total {K : ℕ} (K0 : 0 < K) (t : ℝ) : ∑ d : Fin K, ‖hand K (d / K - t)‖ ^ 2 = 1 := by
  have K1 : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  have one : ∀ d : Fin K, ((‖hand K (d / K - t)‖ ^ 2 : ℝ) : ℂ) = ((K : ℂ)⁻¹) ^ 2 * ∑ k : Fin K, ∑ k' : Fin K, turn (-((k : ℝ) - k') * t) * turn (((k : ℝ) - k') * (d / K)) := fun d => by
    have c : ((‖hand K (d / K - t)‖ ^ 2 : ℝ) : ℂ) = hand K (d / K - t) * conj (hand K (d / K - t)) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have c' : conj (hand K (d / K - t)) = (K : ℂ)⁻¹ * ∑ k : Fin K, turn (-(k * ((d : ℝ) / K - t))) := by simp only [hand, map_mul, map_sum, map_inv₀, Complex.conj_natCast, turn_conj]
    rw [c, c', hand, mul_mul_mul_comm, Finset.sum_mul_sum, ← sq]
    refine congrArg _ (sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_)
    rw [← turn_add, ← turn_add]
    exact congrArg turn (by ring)
  have all : ((∑ d : Fin K, ‖hand K (d / K - t)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, sum_congr rfl fun d _ => one d, ← mul_sum, sum_comm]
    have s : ∀ k : Fin K, ∑ d : Fin K, ∑ k' : Fin K, turn (-((k : ℝ) - k') * t) * turn (((k : ℝ) - k') * (d / K)) = K := fun k => by
      rw [sum_comm]
      simp only [← mul_sum, marks K0]
      rw [sum_eq_single k (fun k' _ h => by rw [if_neg (Ne.symm h), mul_zero]) (fun h => absurd (mem_univ k) h), if_pos rfl]
      simp [turn]
    rw [sum_congr rfl fun k _ => s k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  exact_mod_cast all

/-- Away from the full turns the amplitude is small. -/
theorem hand_small {K : ℕ} (K0 : 0 < K) {r x : ℝ} (r0 : 0 < r) (h1 : r ≤ |x|) (h2 : |x| ≤ 1 - r) : ‖hand K x‖ ≤ 1 / (2 * r * K) := by
  have K1 : (0 : ℝ) < K := by exact_mod_cast K0
  have s : 2 * r ≤ |Real.sin (Real.pi * x)| := by
    have p := Real.pi_pos
    have low : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → 2 * y ≤ Real.sin (Real.pi * y) := fun y y0 y1 => by
      have := Real.mul_le_sin (x := Real.pi * y) (by positivity) (by nlinarith)
      have e : 2 / Real.pi * (Real.pi * y) = 2 * y := by field_simp
      rwa [e] at this
    have a : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * |x|)| := by
      rcases abs_choice x with h | h
      · rw [h]
      · rw [h, mul_neg, Real.sin_neg, abs_neg]
    rw [a]
    refine le_trans ?_ (le_abs_self _)
    by_cases c : |x| ≤ 1 / 2
    · exact le_trans (by linarith) (low |x| (abs_nonneg x) c)
    · have e : Real.sin (Real.pi * |x|) = Real.sin (Real.pi * (1 - |x|)) := by
        rw [show Real.pi * (1 - |x|) = Real.pi - Real.pi * |x| by ring, Real.sin_pi_sub]
      rw [e]
      exact le_trans (by linarith) (low (1 - |x|) (by linarith) (by linarith [not_le.mp c]))
  have d : 4 * r ≤ ‖turn x - 1‖ := by
    have e : turn x - 1 = turn (x / 2) * (2 * Real.sin (Real.pi * x) * Complex.I) := by
      have a : turn x = turn (x / 2) * turn (x / 2) := by rw [← turn_add, add_halves]
      have b : turn (x / 2) * turn (-(x / 2)) = 1 := by
        rw [← turn_add, add_neg_cancel]
        simp [turn]
      have c : (2 * Real.sin (Real.pi * x) * Complex.I : ℂ) = turn (x / 2) - turn (-(x / 2)) := by
        have f : ∀ y : ℝ, turn (y / 2) = Complex.cos (Real.pi * y) + Complex.sin (Real.pi * y) * Complex.I := fun y => by
          rw [turn, ← Complex.exp_mul_I]
          congr 1
          push_cast
          ring
        rw [← neg_div, f, f, Complex.ofReal_neg, mul_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
        push_cast
        ring
      rw [c, mul_sub, b, a]
    rw [e, norm_mul, turn_norm, one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
    linarith
  have g : (∑ k : Fin K, turn (k * x)) * (turn x - 1) = turn x ^ K - 1 := by
    simp only [turn_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k => turn x ^ k) K]
    exact geom_sum_mul _ _
  have n := congrArg norm g
  rw [norm_mul] at n
  have u : ‖turn x ^ K - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_pow, turn_norm, one_pow, norm_one]; norm_num)
  have v : ‖∑ k : Fin K, turn (k * x)‖ ≤ 1 / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left d (norm_nonneg (∑ k : Fin K, turn (k * x)))
    linarith
  rw [hand, norm_mul, norm_inv, Complex.norm_natCast]
  calc (K : ℝ)⁻¹ * ‖∑ k : Fin K, turn (k * x)‖ ≤ (K : ℝ)⁻¹ * (1 / (2 * r)) := mul_le_mul_of_nonneg_left v (by positivity)
    _ = _ := by field_simp

/-- **Almost all of the probability is near.** -/
theorem hand_near {K : ℕ} (K0 : 0 < K) {r t : ℝ} (r0 : 0 < r) (t1 : r ≤ t) (t2 : t ≤ 1 - r) (D : Finset (Fin K)) (hD : ∀ d : Fin K, |(d : ℝ) / K - t| ≤ r → d ∈ D) : 1 - 1 / (4 * r ^ 2 * K) ≤ ∑ d ∈ D, ‖hand K (d / K - t)‖ ^ 2 := by
  classical
  have K1 : (0 : ℝ) < K := by exact_mod_cast K0
  have far : ∀ d ∈ Dᶜ, ‖hand K ((d : ℝ) / K - t)‖ ^ 2 ≤ (1 / (2 * r * K)) ^ 2 := fun d hd => by
    have n : r < |(d : ℝ) / K - t| := not_le.mp fun h => mem_compl.mp hd (hD d h)
    have d1 : (d : ℝ) / K ≤ 1 := by rw [div_le_one K1]; exact_mod_cast d.2.le
    have d0 : 0 ≤ (d : ℝ) / K := by positivity
    exact pow_le_pow_left₀ (norm_nonneg _) (hand_small K0 r0 n.le (abs_le.mpr ⟨by linarith, by linarith⟩)) 2
  have s := sum_add_sum_compl D fun d : Fin K => ‖hand K (d / K - t)‖ ^ 2
  rw [hand_total K0] at s
  have c : ∑ d ∈ Dᶜ, ‖hand K ((d : ℝ) / K - t)‖ ^ 2 ≤ 1 / (4 * r ^ 2 * K) := by
    refine (sum_le_sum far).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have n : ((Dᶜ).card : ℝ) ≤ K := by
      have := card_le_univ Dᶜ
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    calc ((Dᶜ).card : ℝ) * (1 / (2 * r * K)) ^ 2 ≤ K * (1 / (2 * r * K)) ^ 2 := mul_le_mul_of_nonneg_right n (by positivity)
      _ = _ := by field_simp; ring
  linarith

/-- **Several clocks.** The probability that all clocks show marks near to their times is almost one. -/
theorem hands_near {m K : ℕ} (K0 : 0 < K) {r : ℝ} (r0 : 0 < r) {t : Fin m → ℝ} (t1 : ∀ j, r ≤ t j) (t2 : ∀ j, t j ≤ 1 - r) (D : Finset (Fin m → Fin K)) (hD : ∀ d : Fin m → Fin K, (∀ j, |(d j : ℝ) / K - t j| ≤ r) → d ∈ D) : 1 - m / (4 * r ^ 2 * K) ≤ ∑ d ∈ D, ∏ j, ‖hand K (d j / K - t j)‖ ^ 2 := by
  classical
  let G : Fin m → Finset (Fin K) := fun j => univ.filter fun d => |(d : ℝ) / K - t j| ≤ r
  have sub : Fintype.piFinset G ⊆ D := fun d hd => hD d fun j => (mem_filter.mp (Fintype.mem_piFinset.mp hd j)).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun d _ _ => prod_nonneg fun j _ => by positivity)
  rw [← prod_univ_sum (t := G) (f := fun j d => ‖hand K ((d : ℝ) / K - t j)‖ ^ 2)]
  set q := 1 / (4 * r ^ 2 * K)
  have q0 : 0 ≤ q := by positivity
  have one : ∀ j, 1 - q ≤ ∑ d ∈ G j, ‖hand K ((d : ℝ) / K - t j)‖ ^ 2 := fun j => hand_near K0 r0 (t1 j) (t2 j) _ fun d h => mem_filter.mpr ⟨mem_univ _, h⟩
  have e : (m : ℝ) / (4 * r ^ 2 * K) = m * q := by simp only [q]; ring
  rw [e]
  by_cases h : q ≤ 1
  · calc 1 - m * q = 1 + m * (-q) := by ring
      _ ≤ (1 + -q) ^ m := one_add_mul_le_pow (by linarith) m
      _ = ∏ _j : Fin m, (1 - q) := by rw [prod_const, card_univ, Fintype.card_fin, ← sub_eq_add_neg]
      _ ≤ _ := prod_le_prod (fun j _ => by linarith) fun j _ => one j
  · rcases Nat.eq_zero_or_pos m with rfl | m0
    · simp
    · have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have : 1 - m * q ≤ 0 := by nlinarith [not_le.mp h]
      exact this.trans (prod_nonneg fun j _ => sum_nonneg fun d _ => by positivity)

section space
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {m K : ℕ}
open scoped InnerProductSpace

/-- The overlap of the energies `l` with the marks `d`, for `m` clocks. -/
noncomputable def tooth (d l : Fin m → Fin K) : ℂ := ∏ j, (((√K)⁻¹ : ℝ) : ℂ) * turn (l j * (d j / K))

theorem tooth_total (K0 : 0 < K) (l l' : Fin m → Fin K) : ∑ d : Fin m → Fin K, conj (tooth d l) * tooth d l' = if l = l' then 1 else 0 := by
  classical
  have K1 : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  have r : (((√K)⁻¹ : ℝ) : ℂ) * (((√K)⁻¹ : ℝ) : ℂ) = (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]; push_cast; rfl
  have one : ∀ d : Fin m → Fin K, conj (tooth d l) * tooth d l' = ∏ j, (K : ℂ)⁻¹ * turn (((l' j : ℝ) - l j) * (d j / K)) := fun d => by
    rw [tooth, tooth, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, turn_conj, mul_mul_mul_comm, r, ← turn_add]
    exact congrArg (fun x => (K : ℂ)⁻¹ * turn x) (by ring)
  have all := prod_univ_sum (t := fun _ : Fin m => (univ : Finset (Fin K))) (f := fun j d => (K : ℂ)⁻¹ * turn (((l' j : ℝ) - l j) * (d / K)))
  rw [Fintype.piFinset_univ] at all
  rw [sum_congr rfl fun d _ => one d, ← all]
  simp only [← mul_sum, marks K0]
  split_ifs with h
  · subst h
    simp [K1]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ j) (by rw [if_neg fun e => hj (Fin.ext (congrArg Fin.val e)).symm, mul_zero])

/-- **What the dials show.** The part of the state for the marks `d` of all clocks. -/
noncomputable def dial : PiLp 2 (fun _ : Fin m → Fin K => V) →ₗ[ℂ] PiLp 2 (fun _ : Fin m → Fin K => V) where
  toFun Ψ := WithLp.toLp 2 fun d => ∑ l, tooth d l • Ψ l
  map_add' Ψ Φ := by
    ext d
    show ∑ l, tooth d l • (Ψ l + Φ l) = ∑ l, tooth d l • Ψ l + ∑ l, tooth d l • Φ l
    simp only [smul_add, sum_add_distrib]
  map_smul' k Ψ := by
    ext d
    show ∑ l, tooth d l • k • Ψ l = k • ∑ l, tooth d l • Ψ l
    simp only [smul_sum, smul_comm k]

/-- The parts for all marks together have the size of the state. -/
theorem dial_norm (K0 : 0 < K) (Ψ : PiLp 2 (fun _ : Fin m → Fin K => V)) : ‖dial Ψ‖ = ‖Ψ‖ := by
  classical
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have e : ∀ x : V, ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := fun x => by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp only [e]
  calc ∑ d, ⟪∑ l, tooth d l • Ψ l, ∑ l, tooth d l • Ψ l⟫_ℂ = ∑ d, ∑ l, ∑ l', conj (tooth d l) * tooth d l' * ⟪Ψ l, Ψ l'⟫_ℂ := by
        refine sum_congr rfl fun d _ => ?_
        rw [sum_inner]
        refine sum_congr rfl fun l _ => ?_
        rw [inner_sum]
        refine sum_congr rfl fun l' _ => ?_
        rw [inner_smul_left, inner_smul_right, mul_assoc]
    _ = ∑ l, ∑ l', (∑ d, conj (tooth d l) * tooth d l') * ⟪Ψ l, Ψ l'⟫_ℂ := by
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun l' _ => (sum_mul _ _ _).symm
    _ = ∑ l, ⟪Ψ l, Ψ l⟫_ℂ := by
        refine sum_congr rfl fun l _ => ?_
        rw [sum_eq_single l (fun l' _ h => by rw [tooth_total K0, if_neg (Ne.symm h), zero_mul]) (fun h => absurd (mem_univ l) h), tooth_total K0, if_pos rfl, one_mul]

open Classical in
/-- The part of the state with joint readings outside of the set `D`. For a state of length one the square of its length is the probability of such readings. -/
noncomputable def out (D : Set (Fin m → Fin K)) : PiLp 2 (fun _ : Fin m → Fin K => V) →ₗ[ℂ] PiLp 2 (fun _ : Fin m → Fin K => V) where
  toFun Ψ := WithLp.toLp 2 fun d => if d ∈ D then 0 else dial Ψ d
  map_add' Ψ Φ := by
    ext d
    by_cases h : d ∈ D <;> simp [h]
  map_smul' k Ψ := by
    ext d
    by_cases h : d ∈ D <;> simp [h]

theorem out_sq (D : Set (Fin m → Fin K)) [DecidablePred (· ∈ D)] (Ψ : PiLp 2 (fun _ : Fin m → Fin K => V)) : ‖out D Ψ‖ ^ 2 = ∑ d ∈ univ.filter (fun d => d ∉ D), ‖dial Ψ d‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d ∈ D <;> simp [out, h]

theorem out_le (K0 : 0 < K) (D : Set (Fin m → Fin K)) (Ψ : PiLp 2 (fun _ : Fin m → Fin K => V)) : ‖out D Ψ‖ ≤ ‖Ψ‖ := by
  classical
  rw [← dial_norm K0 Ψ, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), out_sq, PiLp.norm_sq_eq_of_L2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => by positivity

/-- A larger set leaves less outside. -/
theorem out_mono {D D' : Set (Fin m → Fin K)} (h : D ⊆ D') (Ψ : PiLp 2 (fun _ : Fin m → Fin K => V)) : ‖out D' Ψ‖ ≤ ‖out D Ψ‖ := by
  classical
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), out_sq, out_sq]
  refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d _ _ => by positivity
  simp only [mem_filter, mem_univ, true_and] at hd ⊢
  exact fun g => hd (h g)

/-- The readings inside and outside together make up the whole. -/
theorem out_split (K0 : 0 < K) (D : Set (Fin m → Fin K)) (Ψ : PiLp 2 (fun _ : Fin m → Fin K => V)) : ‖out D Ψ‖ ^ 2 + ‖out Dᶜ Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
  classical
  rw [← dial_norm K0 Ψ, out_sq, out_sq, PiLp.norm_sq_eq_of_L2, ← sum_filter_not_add_sum_filter univ (fun d => d ∈ D)]
  simp

/-- The state of `m` clocks whose hands are at `t j`, next to the state `v`. The hand goes around once for `t j = 1`. -/
noncomputable def hands (K : ℕ) (t : Fin m → ℝ) (v : V) : PiLp 2 (fun _ : Fin m → Fin K => V) := WithLp.toLp 2 fun l => (∏ j, (((√K)⁻¹ : ℝ) : ℂ) * turn (-(l j * t j))) • v

theorem hands_dial (t : Fin m → ℝ) (v : V) (d : Fin m → Fin K) : dial (hands K t v) d = (∏ j, hand K (d j / K - t j)) • v := by
  classical
  have r : (((√K)⁻¹ : ℝ) : ℂ) * (((√K)⁻¹ : ℝ) : ℂ) = (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]; push_cast; rfl
  show ∑ l : Fin m → Fin K, tooth d l • (∏ j, (((√K)⁻¹ : ℝ) : ℂ) * turn (-(l j * t j))) • v = _
  simp only [smul_smul]
  rw [← sum_smul]
  congr 1
  have all := prod_univ_sum (t := fun _ : Fin m => (univ : Finset (Fin K))) (f := fun j k => (K : ℂ)⁻¹ * turn (k * ((d j : ℝ) / K - t j)))
  rw [Fintype.piFinset_univ] at all
  simp only [hand, mul_sum]
  rw [all]
  refine sum_congr rfl fun l _ => ?_
  rw [tooth, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, r, ← turn_add]
  exact congrArg (fun x => (K : ℂ)⁻¹ * turn x) (by ring)

theorem hands_norm (K0 : 0 < K) (t : Fin m → ℝ) (v : V) : ‖hands K t v‖ = ‖v‖ := by
  classical
  rw [← dial_norm K0, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp only [hands_dial, norm_smul, mul_pow, norm_prod, ← prod_pow]
  have all := prod_univ_sum (t := fun _ : Fin m => (univ : Finset (Fin K))) (f := fun j d => ‖hand K ((d : ℝ) / K - t j)‖ ^ 2)
  rw [Fintype.piFinset_univ] at all
  rw [← sum_mul, ← all]
  simp only [hand_total K0, prod_const_one, one_mul]

/-- **The hands are read near to where they are.** -/
theorem hands_out (K0 : 0 < K) {r : ℝ} (r0 : 0 < r) {t : Fin m → ℝ} (t1 : ∀ j, r ≤ t j) (t2 : ∀ j, t j ≤ 1 - r) (v : V) {D : Set (Fin m → Fin K)} (hD : ∀ d : Fin m → Fin K, (∀ j, |(d j : ℝ) / K - t j| ≤ r) → d ∈ D) : ‖out D (hands K t v)‖ ^ 2 ≤ m / (4 * r ^ 2 * K) * ‖v‖ ^ 2 := by
  classical
  have s := sum_filter_not_add_sum_filter univ (fun d => d ∈ D) fun d => ‖dial (hands K t v) d‖ ^ 2
  have n := PiLp.norm_sq_eq_of_L2 _ (dial (hands K t v))
  rw [dial_norm K0, hands_norm K0] at n
  rw [← n, ← out_sq] at s
  have near := mul_le_mul_of_nonneg_right (hands_near K0 r0 t1 t2 (univ.filter fun d => d ∈ D) fun d h => mem_filter.mpr ⟨mem_univ _, hD d h⟩) (sq_nonneg ‖v‖)
  have e : ∑ d ∈ univ.filter (fun d => d ∈ D), ‖dial (hands K t v) d‖ ^ 2 = (∑ d ∈ univ.filter (fun d => d ∈ D), ∏ j, ‖hand K (d j / K - t j)‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [hands_dial, norm_smul, mul_pow, norm_prod, prod_pow]
  rw [← e] at near
  linarith

/-- **Hands at different places are almost orthogonal.** -/
theorem hands_apart (K0 : 0 < K) {r : ℝ} (r0 : 0 < r) {t t' : Fin m → ℝ} (j : Fin m) (h1 : r ≤ |t j - t' j|) (h2 : |t j - t' j| ≤ 1 - r) (v v' : V) : ‖⟪hands K t v, hands K t' v'⟫_ℂ‖ ≤ 1 / (2 * r * K) * (‖v‖ * ‖v'‖) := by
  classical
  have r1 : (((√K)⁻¹ : ℝ) : ℂ) * (((√K)⁻¹ : ℝ) : ℂ) = (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]; push_cast; rfl
  have e : ⟪hands K t v, hands K t' v'⟫_ℂ = (∏ j, hand K (t j - t' j)) * ⟪v, v'⟫_ℂ := by
    have all := prod_univ_sum (t := fun _ : Fin m => (univ : Finset (Fin K))) (f := fun j k => (K : ℂ)⁻¹ * turn (k * (t j - t' j)))
    rw [Fintype.piFinset_univ] at all
    simp only [hand, mul_sum]
    rw [all, sum_mul, PiLp.inner_apply]
    refine sum_congr rfl fun l _ => ?_
    show ⟪(∏ j, (((√K)⁻¹ : ℝ) : ℂ) * turn (-(l j * t j))) • v, (∏ j, (((√K)⁻¹ : ℝ) : ℂ) * turn (-(l j * t' j))) • v'⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, map_prod, ← prod_mul_distrib]
    refine congrArg (· * _) (prod_congr rfl fun j _ => ?_)
    rw [map_mul, Complex.conj_ofReal, turn_conj, mul_mul_mul_comm, r1, ← turn_add]
    exact congrArg (fun x => (K : ℂ)⁻¹ * turn x) (by ring)
  have low : ∀ x : ℝ, ‖hand K x‖ ≤ 1 := fun x => by
    rw [hand, norm_mul, norm_inv, Complex.norm_natCast]
    have : ‖∑ k : Fin K, turn (k * x)‖ ≤ K := (norm_sum_le _ _).trans (by simp [turn_norm])
    have K1 : (0 : ℝ) < K := by exact_mod_cast K0
    calc (K : ℝ)⁻¹ * ‖∑ k : Fin K, turn (k * x)‖ ≤ (K : ℝ)⁻¹ * K := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := inv_mul_cancel₀ K1.ne'
  rw [e, norm_mul, norm_prod]
  refine mul_le_mul ?_ (norm_inner_le_norm v v') (norm_nonneg _) (by positivity)
  rw [← mul_prod_erase univ _ (mem_univ j)]
  calc ‖hand K (t j - t' j)‖ * ∏ x ∈ univ.erase j, ‖hand K (t x - t' x)‖ ≤ ‖hand K (t j - t' j)‖ * 1 := mul_le_mul_of_nonneg_left (prod_le_one (fun _ _ => norm_nonneg _) fun x _ => low _) (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hand_small K0 r0 h1 h2

/-- **The probability of a joint reading in the set `D`.** -/
noncomputable def chance (D : Set (Fin m → Fin K)) (Ψ : PiLp 2 (fun _ : Fin m → Fin K => V)) : ℝ := ‖out Dᶜ Ψ‖ ^ 2 / ‖Ψ‖ ^ 2

theorem chance_mono (D D' : Set (Fin m → Fin K)) (h : D ⊆ D') (Ψ : PiLp 2 (fun _ : Fin m → Fin K => V)) : chance D Ψ ≤ chance D' Ψ :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (out_mono (Set.compl_subset_compl.mpr h) Ψ) 2) (by positivity)

theorem chance_rest (K0 : 0 < K) (D : Set (Fin m → Fin K)) {Ψ : PiLp 2 (fun _ : Fin m → Fin K => V)} (h : Ψ ≠ 0) : chance D Ψ = 1 - ‖out D Ψ‖ ^ 2 / ‖Ψ‖ ^ 2 := by
  have n : ‖Ψ‖ ^ 2 ≠ 0 := by simpa using h
  rw [chance, eq_sub_iff_add_eq, ← add_div, add_comm, out_split K0, div_self n]

/-- An estimate for a quotient of two numbers that are known up to a small error. -/
theorem shares {W e o q w η : ℝ} (W1 : 1 ≤ W) (e0 : 0 ≤ e) (e1 : e ≤ 1) (o0 : 0 ≤ o) (w0 : 0 ≤ w) (w1 : w ^ 2 ≤ 1) (hq : 1 / 2 ≤ q) (a : |q - 1| ≤ 4 * W ^ 2 * e) (r : |o - w| ≤ 4 * W * e) (small : 56 * W ^ 2 * e ≤ η) : |o ^ 2 / q - w ^ 2| ≤ η := by
  have q0 : 0 < q := by linarith
  have W0 : 0 ≤ W := by linarith
  have p : 0 ≤ W ^ 2 * e := by positivity
  have o1 : w ≤ 1 := by nlinarith
  have s : |o ^ 2 - w ^ 2| ≤ 24 * (W ^ 2 * e) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ o + w), mul_comm]
    have u : o + w ≤ 6 * W := by nlinarith [(abs_le.mp r).2, mul_le_mul_of_nonneg_left e1 W0]
    calc _ ≤ 4 * W * e * (6 * W) := mul_le_mul r u (by positivity) (by positivity)
      _ = _ := by ring
  have t : |w ^ 2 * (q - 1)| ≤ 4 * (W ^ 2 * e) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc w ^ 2 * |q - 1| ≤ 1 * |q - 1| := mul_le_mul_of_nonneg_right w1 (abs_nonneg _)
      _ ≤ _ := by linarith
  have k : o ^ 2 / q - w ^ 2 = ((o ^ 2 - w ^ 2) - w ^ 2 * (q - 1)) / q := by field_simp; ring
  rw [k, abs_div, abs_of_pos q0, div_le_iff₀ q0]
  have η0 : 56 * (W ^ 2 * e) ≤ η := by linarith
  have h := abs_sub (o ^ 2 - w ^ 2) (w ^ 2 * (q - 1))
  have g : 28 * (W ^ 2 * e) ≤ η * q := by nlinarith
  linarith

section moments
variable {ι : Type*} [Fintype ι] {x y : ι → PiLp 2 (fun _ : Fin m → Fin K => V)} {D : ι → Set (Fin m → Fin K)} {w : ι → ℂ} {e : ℝ}

/-- **A sum over moments has the readings of all of them.** The states `x i` belong to different moments. Each is near to a state `y i` of length one, for which the joint readings lie in the set `D i`. The `y i` are almost orthogonal. Then in the sum with the amplitudes `w i` the length is almost one, and the readings in a set are those of the moments that belong to it. -/
theorem whole (K0 : 0 < K) (e0 : 0 ≤ e) (e1 : e ≤ 1) (one : ∀ i, ‖y i‖ = 1) (near : ∀ i, ‖x i - y i‖ ≤ e) (inside : ∀ i, ‖out (D i) (y i)‖ ≤ e) (free : ∀ i k, i ≠ k → ‖⟪y i, y k⟫_ℂ‖ ≤ e) (total : ∑ i, ‖w i‖ ^ 2 = 1) :
    |‖∑ i, w i • x i‖ ^ 2 - 1| ≤ 4 * (∑ i, ‖w i‖) ^ 2 * e ∧ (∀ E, (∀ i, D i ⊆ E) → ‖out E (∑ i, w i • x i)‖ ≤ 2 * (∑ i, ‖w i‖) * e) ∧
      ∀ i E, D i ⊆ E → (∀ k, k ≠ i → D k ⊆ Eᶜ) → |‖out Eᶜ (∑ i, w i • x i)‖ - ‖w i‖| ≤ 4 * (∑ i, ‖w i‖) * e := by
  classical
  set W := ∑ i, ‖w i‖
  have W0 : 0 ≤ W := sum_nonneg fun i _ => norm_nonneg _
  have part : ∀ (s : Finset ι) (f : ι → PiLp 2 (fun _ : Fin m → Fin K => V)) (b : ℝ), 0 ≤ b → (∀ i ∈ s, ‖f i‖ ≤ b) → ‖∑ i ∈ s, w i • f i‖ ≤ W * b := fun s f b b0 h => by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ s, ‖w i • f i‖ ≤ ∑ i ∈ s, ‖w i‖ * b := sum_le_sum fun i hi => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)
      _ = (∑ i ∈ s, ‖w i‖) * b := (sum_mul _ _ _).symm
      _ ≤ W * b := mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => norm_nonneg _) b0
  have out1 : ∀ E, (∀ i, D i ⊆ E) → ∀ i, ‖out E (x i)‖ ≤ 2 * e := fun E h i => by
    have s : out E (x i) = out E (x i - y i) + out E (y i) := by rw [← map_add, sub_add_cancel]
    rw [s]
    exact (norm_add_le _ _).trans (by linarith [(out_le K0 E (x i - y i)).trans (near i), (out_mono (h i) (y i)).trans (inside i)])
  refine ⟨?_, fun E h => ?_, fun i E hi hk => ?_⟩
  · have dist : ‖∑ i, w i • x i - ∑ i, w i • y i‖ ≤ W * e := by
      rw [← sum_sub_distrib]
      simp only [← smul_sub]
      exact part univ (fun i => x i - y i) e e0 fun i _ => near i
    have size : ‖∑ i, w i • y i‖ ≤ W := by simpa using part univ y 1 zero_le_one fun i _ => (one i).le
    have sq : |‖∑ i, w i • y i‖ ^ 2 - 1| ≤ W ^ 2 * e := by
      have c : ((‖∑ i, w i • y i‖ ^ 2 - 1 : ℝ) : ℂ) = ∑ i, ∑ k, conj (w i) * w k * (if i = k then 0 else ⟪y i, y k⟫_ℂ) := by
        have a : ((‖∑ i, w i • y i‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ k, conj (w i) * w k * ⟪y i, y k⟫_ℂ := by
          have b : ((‖∑ i, w i • y i‖ ^ 2 : ℝ) : ℂ) = ⟪∑ i, w i • y i, ∑ i, w i • y i⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
          rw [b, sum_inner]
          refine sum_congr rfl fun i _ => ?_
          rw [inner_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [inner_smul_left, inner_smul_right, mul_assoc]
        have b : (1 : ℂ) = ∑ i, ∑ k, conj (w i) * w k * (if i = k then 1 else 0) := by
          have t : ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [total]; norm_num
          refine t.symm.trans ?_
          rw [Complex.ofReal_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_eq_single i (fun k _ h => by rw [if_neg (Ne.symm h), mul_zero]) (fun h => absurd (mem_univ i) h), if_pos rfl, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_sub, a, Complex.ofReal_one, b, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        split_ifs with h
        · subst h
          have : ⟪y i, y i⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, one i]; norm_num
          rw [this, mul_one, mul_zero, sub_self]
        · rw [mul_zero, sub_zero]
      rw [← Real.norm_eq_abs, ← Complex.norm_real, c]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖∑ k, conj (w i) * w k * (if i = k then 0 else ⟪y i, y k⟫_ℂ)‖ ≤ ∑ i, ∑ k, ‖w i‖ * ‖w k‖ * e := by
            refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
            rw [norm_mul, norm_mul, RCLike.norm_conj]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            split_ifs with h
            · simpa using e0
            · exact free i k h
        _ = W ^ 2 * e := by
            rw [sq, sum_mul_sum, sum_mul]
            exact sum_congr rfl fun i _ => (sum_mul _ _ _).symm
    have s1 : |‖∑ i, w i • x i‖ ^ 2 - ‖∑ i, w i • y i‖ ^ 2| ≤ 3 * W ^ 2 * e := by
      have d := (abs_norm_sub_norm_le (∑ i, w i • x i) (∑ i, w i • y i)).trans dist
      have up : ‖∑ i, w i • x i‖ ≤ W + W * e := by linarith [(abs_le.mp d).2]
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖∑ i, w i • x i‖ + ‖∑ i, w i • y i‖), mul_comm]
      calc |‖∑ i, w i • x i‖ - ‖∑ i, w i • y i‖| * (‖∑ i, w i • x i‖ + ‖∑ i, w i • y i‖) ≤ W * e * (3 * W) := by
            refine mul_le_mul d ?_ (by positivity) (by positivity)
            nlinarith [mul_le_mul_of_nonneg_left e1 W0]
        _ = _ := by ring
    have := abs_sub_le (‖∑ i, w i • x i‖ ^ 2) (‖∑ i, w i • y i‖ ^ 2) 1
    linarith
  · rw [map_sum]
    simp only [map_smul]
    refine (part univ (fun i => out E (x i)) (2 * e) (by linarith) fun i _ => out1 E h i).trans (by linarith)
  · have rest : ‖out Eᶜ (∑ k, w k • x k) - w i • out Eᶜ (x i)‖ ≤ W * (2 * e) := by
      rw [← add_sum_erase univ _ (mem_univ i), map_add, map_smul, add_sub_cancel_left, map_sum]
      simp only [map_smul]
      refine part (univ.erase i) (fun k => out Eᶜ (x k)) (2 * e) (by linarith) fun k hk' => ?_
      have s : out Eᶜ (x k) = out Eᶜ (x k - y k) + out Eᶜ (y k) := by rw [← map_add, sub_add_cancel]
      show ‖out Eᶜ (x k)‖ ≤ _
      rw [s]
      exact (norm_add_le _ _).trans (by linarith [(out_le K0 Eᶜ (x k - y k)).trans (near k), (out_mono (hk k (mem_erase.mp hk').1) (y k)).trans (inside k)])
    have mine : |‖out Eᶜ (x i)‖ - 1| ≤ 2 * e := by
      have a := (abs_norm_sub_norm_le (out Eᶜ (x i)) (out Eᶜ (y i))).trans ((by rw [← map_sub] : ‖out Eᶜ (x i) - out Eᶜ (y i)‖ = ‖out Eᶜ (x i - y i)‖).le.trans ((out_le K0 Eᶜ (x i - y i)).trans (near i)))
      have b := out_split K0 E (y i)
      have c := (out_mono hi (y i)).trans (inside i)
      have d := (out_le K0 Eᶜ (y i)).trans (one i).le
      rw [one i] at b
      have n0 := norm_nonneg (out E (y i))
      have n1 := norm_nonneg (out Eᶜ (y i))
      have l : 1 - e ≤ ‖out Eᶜ (y i)‖ := by nlinarith
      rw [abs_le] at a ⊢
      constructor <;> linarith
    have wi : ‖w i‖ ≤ W := single_le_sum (f := fun i => ‖w i‖) (fun i _ => norm_nonneg _) (mem_univ i)
    have a := (abs_norm_sub_norm_le _ _).trans rest
    rw [norm_smul] at a
    have b : |‖w i‖ * ‖out Eᶜ (x i)‖ - ‖w i‖| ≤ W * (2 * e) := by
      rw [show ‖w i‖ * ‖out Eᶜ (x i)‖ - ‖w i‖ = ‖w i‖ * (‖out Eᶜ (x i)‖ - 1) by ring, abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul wi mine (abs_nonneg _) W0
    have := abs_sub_le ‖out Eᶜ (∑ k, w k • x k)‖ (‖w i‖ * ‖out Eᶜ (x i)‖) ‖w i‖
    linarith

/-- **The same for the probabilities.** -/
theorem whole_chance (K0 : 0 < K) (e0 : 0 ≤ e) (one : ∀ i, ‖y i‖ = 1) (near : ∀ i, ‖x i - y i‖ ≤ e) (inside : ∀ i, ‖out (D i) (y i)‖ ≤ e) (free : ∀ i k, i ≠ k → ‖⟪y i, y k⟫_ℂ‖ ≤ e) (total : ∑ i, ‖w i‖ ^ 2 = 1)
    {η : ℝ} (η1 : η ≤ 1) (small : 56 * (∑ i, ‖w i‖) ^ 2 * e ≤ η) :
    (∀ E, (∀ i, D i ⊆ E) → 1 - η ≤ chance E (∑ i, w i • x i)) ∧ (∀ i E, D i ⊆ E → (∀ k, k ≠ i → D k ⊆ Eᶜ) → |chance E (∑ i, w i • x i) - ‖w i‖ ^ 2| ≤ η) ∧
      ∀ E, (∀ i, D i ⊆ Eᶜ) → chance E (∑ i, w i • x i) ≤ η := by
  set W := ∑ i, ‖w i‖
  have W0 : 0 ≤ W := sum_nonneg fun i _ => norm_nonneg _
  have W1 : 1 ≤ W ^ 2 := by
    rw [← total]
    exact sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
  have W1' : 1 ≤ W := by nlinarith
  have w1 : ∀ i, ‖w i‖ ^ 2 ≤ 1 := fun i => by
    rw [← total]
    exact single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
  have e2 : W ^ 2 * e ≤ 1 / 56 := by linarith
  have e1 : e ≤ 1 := by nlinarith
  obtain ⟨a, b, c⟩ := whole K0 e0 e1 one near inside free total
  set Ψ := ∑ i, w i • x i
  have q : 1 / 2 ≤ ‖Ψ‖ ^ 2 := by linarith [(abs_le.mp a).1]
  have q0 : 0 < ‖Ψ‖ ^ 2 := by linarith
  have n : Ψ ≠ 0 := fun h => by rw [h] at q0; simp at q0
  have few : ∀ E, ‖out E Ψ‖ ≤ 2 * W * e → ‖out E Ψ‖ ^ 2 / ‖Ψ‖ ^ 2 ≤ η := fun E h => by
    rw [div_le_iff₀ q0]
    have h1 : ‖out E Ψ‖ ^ 2 ≤ (2 * W * e) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have h2 : (2 * W * e) ^ 2 ≤ 4 * (W ^ 2 * e) := by nlinarith [mul_nonneg (sq_nonneg W) e0]
    nlinarith
  refine ⟨fun E h => ?_, fun i E h h' => ?_, fun E h => few _ (b _ h)⟩
  · rw [chance_rest K0 E n]
    linarith [few E (b E h)]
  · exact shares W1' e0 e1 (norm_nonneg _) (norm_nonneg (w i)) (w1 i) q a (c i E h h') small
end moments
end space

#print axioms turn_add
#print axioms turn_conj
#print axioms turn_norm
#print axioms turn_mul
#print axioms turn_int
#print axioms marks
#print axioms hand_total
#print axioms hand_small
#print axioms hand_near
#print axioms hands_near
#print axioms tooth_total
#print axioms dial_norm
#print axioms out_sq
#print axioms out_le
#print axioms out_mono
#print axioms out_split
#print axioms hands_dial
#print axioms hands_norm
#print axioms hands_out
#print axioms hands_apart
#print axioms chance_mono
#print axioms chance_rest
#print axioms shares
#print axioms whole
#print axioms whole_chance
end Dials
