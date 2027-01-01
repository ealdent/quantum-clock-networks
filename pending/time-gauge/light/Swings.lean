import Atomlight

/- **Things happen in a state that never changes.** Light and matter are in a state that never changes. By `Atomlight` it is a mixture of histories in which the waves go on. Here it is shown how much the matter does in these histories: at least as much as it is connected with one of the waves. In the example an atom goes up and down for ever, while the state as a whole stands still, and the chance to find the atom up is one half at all times. -/
namespace Swings
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight Atomlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only

section general
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {J : Type*} [Fintype J] {b P : V →L[ℂ] V} {δ p r : ℝ} {c u : ℂ} {z : J → ℂ}

/-- If the hand `b` points nearly at `z j` in the part `j`, then the connection of `P` with the hand is the average of what `P` shows, with the positions of the hand as weights. The connection is `c` up to `r`. -/
theorem tied {ψ : J → V} (one : ∑ j, ‖ψ j‖ ^ 2 = 1) (d0 : 0 ≤ δ) (hP : ‖P‖ ≤ p) (goes : ∑ j, ‖b (ψ j) - z j • ψ j‖ ^ 2 ≤ δ ^ 2) (mean : ‖∑ j, ⟪ψ j, adjoint b (P (ψ j))⟫_ℂ - c‖ ≤ r) : ‖∑ j, conj (z j) * ⟪ψ j, P (ψ j)⟫_ℂ - c‖ ≤ δ * p + r := by
  have p0 : 0 ≤ p := (norm_nonneg _).trans hP
  have e : ∀ j, conj (z j) * ⟪ψ j, P (ψ j)⟫_ℂ - ⟪ψ j, adjoint b (P (ψ j))⟫_ℂ = -⟪b (ψ j) - z j • ψ j, P (ψ j)⟫_ℂ := fun j => by
    rw [adjoint_inner_right, inner_sub_left, inner_smul_left]
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j, ⟪ψ j, adjoint b (P (ψ j))⟫_ℂ) _).trans (add_le_add ?_ mean)
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => e j]
  have each : ∀ j ∈ Finset.univ, ‖-⟪b (ψ j) - z j • ψ j, P (ψ j)⟫_ℂ‖ ≤ ‖b (ψ j) - z j • ψ j‖ * ‖ψ j‖ * p := fun j _ => by
    rw [norm_neg]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [mul_comm]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  refine (norm_sum_le_of_le _ each).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ p0
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖b (ψ j) - z j • ψ j‖) fun j => ‖ψ j‖
  rw [one, Real.sqrt_one, mul_one] at cs
  exact cs.trans (Real.sqrt_le_iff.mpr ⟨d0, goes⟩)

/-- **What is connected with a hand that moves, changes.** At two moments the hand points at `z j` and at `z j * u`. The connection of `P` with the hand is the same number `c` at both moments, up to `r`, because the state as a whole does not change. Then what `P` shows in the parts has changed, in the sum over the parts by at least the size of `c` times the way that the hand has gone. -/
theorem change {ψ φ : J → V} (one : ∑ j, ‖ψ j‖ ^ 2 = 1) (one' : ∑ j, ‖φ j‖ ^ 2 = 1) (z1 : ∀ j, ‖z j‖ = 1) (u1 : ‖u‖ = 1) (d0 : 0 ≤ δ) (hP : ‖P‖ ≤ p) (goes : ∑ j, ‖b (ψ j) - z j • ψ j‖ ^ 2 ≤ δ ^ 2) (goes' : ∑ j, ‖b (φ j) - (z j * u) • φ j‖ ^ 2 ≤ δ ^ 2) (mean : ‖∑ j, ⟪ψ j, adjoint b (P (ψ j))⟫_ℂ - c‖ ≤ r) (mean' : ‖∑ j, ⟪φ j, adjoint b (P (φ j))⟫_ℂ - c‖ ≤ r) :
    ‖c‖ * ‖u - 1‖ - 2 * (δ * p + r) ≤ ∑ j, ‖⟪φ j, P (φ j)⟫_ℂ - ⟪ψ j, P (ψ j)⟫_ℂ‖ := by
  have a := tied one d0 hP goes mean
  have a' := tied one' d0 hP goes' mean'
  set A := ∑ j, conj (z j) * ⟪ψ j, P (ψ j)⟫_ℂ
  set B := ∑ j, conj (z j) * ⟪φ j, P (φ j)⟫_ℂ with hB
  have uu : u * conj u = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, u1]; simp
  have e : ∑ j, conj (z j * u) * ⟪φ j, P (φ j)⟫_ℂ = conj u * B := by
    rw [hB, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
  have a2 : ‖B - u * c‖ ≤ δ * p + r := by
    have : B - u * c = u * (conj u * B - c) := by rw [mul_sub, ← mul_assoc, uu, one_mul]
    rw [this, norm_mul, u1, one_mul, ← e]
    exact a'
  have d : ‖B - A‖ ≤ ∑ j, ‖⟪φ j, P (φ j)⟫_ℂ - ⟪ψ j, P (ψ j)⟫_ℂ‖ := by
    rw [hB, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le _ fun j _ => le_of_eq ?_
    rw [← mul_sub, norm_mul, RCLike.norm_conj, z1, one_mul]
  have t : ‖c‖ * ‖u - 1‖ ≤ ‖B - A‖ + ‖B - u * c‖ + ‖A - c‖ := by
    have : c * (u - 1) = (B - A) - (B - u * c) + (A - c) := by ring
    rw [← norm_mul, this]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
  linarith

/-- How far a hand has gone. -/
theorem way (x : ℝ) : ‖turn x - 1‖ = 2 * |Real.sin (x / 2)| := by
  have h : ‖turn x - 1‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
    have re : (turn x).re = Real.cos x := by rw [turn]; simp [Complex.exp_re]
    have im : (turn x).im = Real.sin x := by rw [turn]; simp [Complex.exp_im]
    have c : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul (x / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      rw [this, Real.cos_sq']
      ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, re, im, Complex.one_re, Complex.one_im, mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq x]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

end general

section light
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

theorem backs (i k : κ) : adjoint (hand (W := W) i) * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * adjoint (hand (W := W) i) := by
  rw [hand_take, hand_take]
  exact (put_com _ _).eq

/-- **Things happen in the histories.** Light and matter are in a state `Φ` that never changes, and the waves of `s` are never empty. For each stretch of time `T` and each small `δ` there is a mixture as in `Atomlight.sure`. At every time it shows exactly what `Φ` shows, and in each history the matter obeys Schrödinger's equation with a classical wave. Take any quantity `P` of the matter, or any other one that leaves the reversed hands alone. In `Φ` its mean never changes. In the histories it changes. From the time `0` to the time `t` the changes, added up over the histories, are at least the connection of `P` with the hand of a wave `k` in `Φ`, times the way that this hand has gone, up to `2 δ ‖P‖`. -/
theorem happens [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (s : Finset κ) (hU : Evolves (law f R) U fun _ => push hand (fun k => beside (g k)) s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (never : ∀ k ∈ s, ‖hand k Φ‖ = 1) {T : ℝ} (T0 : 0 ≤ T) {δ : ℝ} (d0 : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ δ ^ 2) ∧
      (∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive g (fun k => -f k) s (w j))) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ δ ^ 2) ∧
      ∀ P : Field κ W →L[ℂ] Field κ W, (∀ k ∈ s, P * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * P) →
        ∑ j, ⟪U t (χ j), P (U t (χ j))⟫_ℂ = ⟪Φ, P Φ⟫_ℂ ∧
        ∀ k ∈ s, ‖⟪hand k Φ, P Φ⟫_ℂ‖ * (2 * |Real.sin (f k * t / 2)|) - 2 * (δ * ‖P‖) ≤ ∑ j, ‖⟪U t (χ j), P (U t (χ j))⟫_ℂ - ⟪U 0 (χ j), P (U 0 (χ j))⟫_ℂ‖ := by
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := sure g s hU one rest never T0 d0
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨a, m, l⟩ := all t t0 tT
  obtain ⟨a', m', -⟩ := all 0 le_rfl T0
  refine ⟨a, l, fun P hP => ⟨m P hP, fun k hk => ?_⟩⟩
  -- the connection of `P` with the hand is the same at both moments
  have com : ∀ i ∈ s, (adjoint (hand (W := W) k) * P) * adjoint (hand (W := W) i) = adjoint (hand (W := W) i) * (adjoint (hand (W := W) k) * P) := fun i hi => by
    have h := (backs i k : adjoint (hand (W := W) i) * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * adjoint (hand (W := W) i))
    rw [mul_assoc, hP i hi, ← mul_assoc, ← h, mul_assoc]
  have c := m _ com
  have c' := m' _ com
  simp only [ContinuousLinearMap.mul_apply] at c c'
  have z : ∀ j, w j k * turn (-f k * 0) = w j k := fun j => by rw [mul_zero]; simp [turn]
  have b0 := a' k hk
  simp only [z] at b0
  have r := change (V := Field κ W) (P := P) (p := ‖P‖) (by simpa only [LinearIsometryEquiv.norm_map] using sum) (by simpa only [LinearIsometryEquiv.norm_map] using sum) (fun j => w1 j k) (turn_norm _) d0.le le_rfl b0 (a k hk) (by rw [c', sub_self, norm_zero]) (by rw [c, sub_self, norm_zero])
  rw [adjoint_inner_right, way, neg_mul, neg_div, Real.sin_neg, abs_neg, add_zero] at r
  exact r

section example_
variable {up low : W} {g p : W →L[ℂ] W} {k c : κ} {a e : ℝ}

/-- **An atom, a wave that drives it, and a second wave.** Atom and driving wave share one quantum in two ways, and the second wave has one more quantum in the second way. Both ways have the same energy if a quantum of the second wave has the energy that belongs to the swinging of the atom. -/
noncomputable def both (up low : W) (k c : κ) (n : κ →₀ ℕ) : Field κ W := ((√2 : ℝ) : ℂ)⁻¹ • (shared up low k n + shared up (-low) k (n + Finsupp.single c 1))

theorem half : (((√2 : ℝ) : ℂ)⁻¹) * (((√2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
  norm_num

omit [CompleteSpace W] in
theorem take_both (q n : κ →₀ ℕ) : take q (both up low k c (n + q)) = both up low k c n := by
  rw [both, map_smul, map_add, take_shared, add_right_comm, take_shared, both]

omit [Countable κ] [CompleteSpace W] in
/-- The state at the patterns. -/
theorem both_at (n m : κ →₀ ℕ) [∀ x y : κ →₀ ℕ, Decidable (x = y)] : both up low k c n m = (1 / 2 : ℂ) • ((if m = n then up else 0) + (if m = n + Finsupp.single k 1 then low else 0) + ((if m = n + Finsupp.single c 1 then up else 0) + if m = n + Finsupp.single c 1 + Finsupp.single k 1 then -low else 0)) := by
  rw [both, at_smul, at_add, shared, shared, at_smul, at_smul, at_add, at_add, only_at, only_at, only_at, only_at, ← smul_add, smul_smul, half]

omit [Countable κ] in
theorem both_inner (n : κ →₀ ℕ) (Ψ : Field κ W) : ⟪both up low k c n, Ψ⟫_ℂ = (((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹) * (⟪up, Ψ n⟫_ℂ + ⟪low, Ψ (n + Finsupp.single k 1)⟫_ℂ + (⟪up, Ψ (n + Finsupp.single c 1)⟫_ℂ - ⟪low, Ψ (n + Finsupp.single c 1 + Finsupp.single k 1)⟫_ℂ)) := by
  have r : conj (((√2 : ℝ) : ℂ)⁻¹) = ((√2 : ℝ) : ℂ)⁻¹ := by rw [map_inv₀, Complex.conj_ofReal]
  rw [both, shared, shared, inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left, inner_add_left, inner_add_left, only_inner, only_inner, only_inner, only_inner, inner_neg_left, r]
  ring

omit [Countable κ] [CompleteSpace W] in
/-- The four patterns of the state, and two that do not occur in it. -/
theorem places (kc : k ≠ c) (n : κ →₀ ℕ) :
    both up low k c n n = (1 / 2 : ℂ) • up ∧ both up low k c n (n + Finsupp.single k 1) = (1 / 2 : ℂ) • low ∧ both up low k c n (n + Finsupp.single c 1) = (1 / 2 : ℂ) • up ∧ both up low k c n (n + Finsupp.single c 1 + Finsupp.single k 1) = -((1 / 2 : ℂ) • low) ∧
      both up low k c (n + Finsupp.single c 1) n = 0 ∧ both up low k c (n + Finsupp.single c 1) (n + Finsupp.single k 1) = 0 := by
  classical
  have at_k : ∀ {x y : κ →₀ ℕ}, x k ≠ y k → x ≠ y := fun h e => h (by rw [e])
  have at_c : ∀ {x y : κ →₀ ℕ}, x c ≠ y c → x ≠ y := fun h e => h (by rw [e])
  have ck := kc.symm
  have d1 : n ≠ n + Finsupp.single k 1 := at_k (by simp)
  have d2 : n ≠ n + Finsupp.single c 1 := at_c (by simp)
  have d3 : n ≠ n + Finsupp.single c 1 + Finsupp.single k 1 := at_c (by simp [ck])
  have d4 : n + Finsupp.single k 1 ≠ n + Finsupp.single c 1 := at_k (by simp [kc])
  have d5 : n + Finsupp.single k 1 ≠ n + Finsupp.single c 1 + Finsupp.single k 1 := at_c (by simp [ck])
  have d6 : n + Finsupp.single c 1 ≠ n + Finsupp.single c 1 + Finsupp.single k 1 := at_k (by simp [kc])
  have d7 : n ≠ n + Finsupp.single c 1 + Finsupp.single c 1 := at_c (by simp [add_assoc])
  have d8 : n ≠ n + Finsupp.single c 1 + Finsupp.single c 1 + Finsupp.single k 1 := at_k (by simp [kc])
  have d9 : n + Finsupp.single k 1 ≠ n + Finsupp.single c 1 + Finsupp.single c 1 := at_k (by simp [kc])
  have d10 : n + Finsupp.single k 1 ≠ n + Finsupp.single c 1 + Finsupp.single c 1 + Finsupp.single k 1 := at_c (by simp [ck, add_assoc])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [both_at]
  · rw [if_pos rfl, if_neg d1, if_neg d2, if_neg d3, add_zero, add_zero, add_zero]
  · rw [if_neg d1.symm, if_pos rfl, if_neg d4, if_neg d5, zero_add, add_zero, add_zero]
  · rw [if_neg d2.symm, if_neg d4.symm, if_pos rfl, if_neg d6, zero_add, zero_add, add_zero]
  · rw [if_neg d3.symm, if_neg d5.symm, if_neg d6.symm, if_pos rfl, zero_add, zero_add, zero_add, smul_neg]
  · rw [if_neg d2, if_neg d3, if_neg d7, if_neg d8, zero_add, add_zero, smul_zero]
  · rw [if_neg d4, if_neg d5, if_neg d9, if_neg d10, zero_add, add_zero, smul_zero]

omit [Countable κ] in
theorem both_one (hu : ‖up‖ = 1) (hl : ‖low‖ = 1) (kc : k ≠ c) (n : κ →₀ ℕ) : ‖both up low k c n‖ = 1 := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := places (up := up) (low := low) kc n
  have uu : ⟪up, up⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
  have ll : ⟪low, low⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hl]; norm_num
  have h : ⟪both up low k c n, both up low k c n⟫_ℂ = 1 := by
    rw [both_inner, h1, h2, h3, h4, half, inner_neg_right, inner_smul_right, inner_smul_right, uu, ll]
    norm_num
  have h' : ((‖both up low k c n‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one, ← h, inner_self_eq_norm_sq_to_K]
    norm_cast
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (Complex.ofReal_injective h')

omit [Countable κ] in
/-- **The chance to find the atom up is one half** in the state that never changes. -/
theorem even_chance (hu : ‖up‖ = 1) (p1 : p up = up) (p2 : p low = 0) (kc : k ≠ c) (n : κ →₀ ℕ) : ⟪both up low k c n, beside p (both up low k c n)⟫_ℂ = 1 / 2 := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := places (up := up) (low := low) kc n
  have uu : ⟪up, up⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
  rw [both_inner, beside_at, beside_at, beside_at, beside_at, h1, h2, h3, h4, half, map_neg, map_smul, map_smul, p1, p2, smul_zero, neg_zero, inner_zero_right, inner_smul_right, uu]
  norm_num

omit [Countable κ] in
/-- **Being up is connected with the second wave.** -/
theorem connected (hu : ‖up‖ = 1) (p1 : p up = up) (p2 : p low = 0) (kc : k ≠ c) (n : κ →₀ ℕ) : ⟪both up low k c n, beside p (both up low k c (n + Finsupp.single c 1))⟫_ℂ = 1 / 4 := by
  obtain ⟨-, -, -, -, h5, h6⟩ := places (up := up) (low := low) kc n
  obtain ⟨h1, h2, -, -, -, -⟩ := places (up := up) (low := low) kc (n + Finsupp.single c 1)
  have uu : ⟪up, up⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
  rw [both_inner, beside_at, beside_at, beside_at, beside_at, h5, h6, h1, h2, half, map_smul, map_smul, map_zero, p1, p2, smul_zero, inner_zero_right, inner_zero_right, inner_smul_right, uu]
  norm_num

/-- A wave without force on the matter can be counted in. -/
theorem wide_push [DecidableEq κ] (kc : k ≠ c) (g : W →L[ℂ] W) : push hand (fun i => beside (κ := κ) (if i = k then g else 0)) {k, c} = push hand (fun _ => beside g) {k} := by
  have z : beside (κ := κ) (0 : W →L[ℂ] W) = 0 := by simpa using beside_smul (κ := κ) (0 : ℂ) (0 : W →L[ℂ] W)
  rw [push, push, Finset.sum_pair kc, Finset.sum_singleton, if_pos rfl, if_neg kc.symm, z, zero_mul, map_zero, add_zero, add_zero]

omit [Countable κ] in
theorem wide_drive [DecidableEq κ] (kc : k ≠ c) (g : W →L[ℂ] W) (ω : κ → ℝ) (w : κ → ℂ) : drive (fun i => if i = k then g else 0) ω {k, c} w = drive (fun _ => g) ω {k} w := by
  funext t
  rw [drive, drive, Finset.sum_pair kc, Finset.sum_singleton, if_pos rfl, if_neg kc.symm, smul_zero, map_zero, add_zero, add_zero]

/-- **The state never changes.** The two ways in which the atom is swung have different energies, and the quantum of the second wave makes up for the difference. -/
theorem both_rests (g1 : g low = (a : ℂ) • up) (g2 : g up = 0) (g3 : adjoint g up = (a : ℂ) • low) (g4 : adjoint g low = 0) (r1 : ∀ t, R t up = turn (-(e + f k) * t) • up) (r2 : ∀ t, R t low = turn (-e * t) • low) (fc : f c = 2 * a) (n : κ →₀ ℕ) (t : ℝ) :
    ∃ q : ℂ, after (law f R) (push_sym hand (fun _ => beside (κ := κ) g) {k}) t (both up low k c (n + Finsupp.single k 1)) = q • both up low k c (n + Finsupp.single k 1) := by
  have h1 := shared_rests (f := f) (R := R) g1 g2 g3 g4 r1 r2 n t
  have h2 := shared_rests (f := f) (R := R) (up := up) (low := -low) (a := -a) (by rw [map_neg, g1, Complex.ofReal_neg, neg_smul]) g2 (by rw [g3, Complex.ofReal_neg, neg_smul_neg]) (by rw [map_neg, g4, neg_zero]) r1 (fun t => by rw [map_neg, r2, smul_neg]) (n + Finsupp.single c 1) t
  have en : -(-a + energy f (n + Finsupp.single c 1 + Finsupp.single k 1) + e + f k) * t = -(a + energy f (n + Finsupp.single k 1) + e + f k) * t := by
    rw [energy_add, energy_add, energy_add, energy_one, energy_one, Nat.cast_one, fc]
    ring
  rw [en, add_right_comm] at h2
  refine ⟨turn (-(a + energy f (n + Finsupp.single k 1) + e + f k) * t), ?_⟩
  rw [both, map_smul, map_add, h1, h2, ← smul_add, smul_comm]

/-- **An atom goes up and down in a state that never changes.** The atom has the levels `low` and `up`. The wave `k` drives it: it takes up a quantum and gives it back, with the strength `a`. A second wave `c` does nothing to the atom. The law `U` of atom and waves is written down and does not depend on time. The state `Φ` never changes, and in it the chance to find the atom up is one half at all times. For every stretch of time `T` and every small `δ` it is a mixture of finitely many histories `χ j`. In each of them both waves go on. The atom follows Schrödinger's equation with a force that turns with the frequency of the wave `k`. And the chance to find the atom up changes: from the time `0` to the time `t` by at least `|sin (a t)| / 2 - 2 δ`, added up over the histories with their weights. So after the time `π / (2 a)` the change is nearly one half or more, and later the atom comes back. -/
theorem swings [DecidableEq κ] (hu : ‖up‖ = 1) (hl : ‖low‖ = 1) (g1 : g low = (a : ℂ) • up) (g2 : g up = 0) (g3 : adjoint g up = (a : ℂ) • low) (g4 : adjoint g low = 0) (r1 : ∀ t, R t up = turn (-(e + f k) * t) • up) (r2 : ∀ t, R t low = turn (-e * t) • low) (takes : ∀ t x, g (R t x) = turn (f k * t) • R t (g x))
    (kc : k ≠ c) (fc : f c = 2 * a) (p1 : p up = up) (p2 : p low = 0) (small : ‖p‖ ≤ 1)
    {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (hU : U = after (law f R) (push_sym hand (fun _ => beside (κ := κ) g) {k})) (n : κ →₀ ℕ) {Φ : Field κ W} (hΦ : Φ = both up low k c (n + Finsupp.single c 1 + Finsupp.single k 1)) {T : ℝ} (T0 : 0 ≤ T) {δ : ℝ} (d0 : 0 < δ) :
    ‖Φ‖ = 1 ∧ (∀ t, ∃ q : ℂ, U t Φ = q • Φ) ∧ ⟪Φ, beside p Φ⟫_ℂ = 1 / 2 ∧
      ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
        (∀ i ∈ ({k, c} : Finset κ), ∑ j, ‖hand i (U t (χ j)) - (w j i * turn (-f i * t)) • U t (χ j)‖ ^ 2 ≤ δ ^ 2) ∧
        ∑ j, ‖U t (χ j) - law f (after R (drive_sym (fun _ => g) (fun i => -f i) {k} (w j) 0)) t (χ j)‖ ^ 2 ≤ δ ^ 2 ∧
        ∑ j, ⟪U t (χ j), beside p (U t (χ j))⟫_ℂ = 1 / 2 ∧
        |Real.sin (a * t)| / 2 - 2 * δ ≤ ∑ j, ‖⟪U t (χ j), beside p (U t (χ j))⟫_ℂ - ⟪U 0 (χ j), beside p (U 0 (χ j))⟫_ℂ‖ := by
  have norm1 : ‖Φ‖ = 1 := by rw [hΦ]; exact both_one hu hl kc _
  have hk : hand k Φ = both up low k c (n + Finsupp.single c 1) := by rw [hΦ, hand_take, take_both]
  have hc : hand c Φ = both up low k c (n + Finsupp.single k 1) := by rw [hΦ, hand_take, add_right_comm, take_both]
  have rest : ∀ t, ∃ q : ℂ, U t Φ = q • Φ := fun t => by rw [hU, hΦ]; exact both_rests g1 g2 g3 g4 r1 r2 fc _ t
  have half_ : ⟪Φ, beside p Φ⟫_ℂ = 1 / 2 := by rw [hΦ]; exact even_chance hu p1 p2 kc _
  have link : ⟪hand c Φ, beside p Φ⟫_ℂ = 1 / 4 := by rw [hc, hΦ, add_right_comm]; exact connected hu p1 p2 kc _
  have never : ∀ i ∈ ({k, c} : Finset κ), ‖hand i Φ‖ = 1 := fun i hi => by
    rcases Finset.mem_insert.mp hi with h | h
    · rw [h, hk]; exact both_one hu hl kc _
    · rw [Finset.mem_singleton.mp h, hc]; exact both_one hu hl kc _
  have tk : ∀ j ∈ ({k} : Finset κ), ∀ t x, g (R t x) = turn (f j * t) • R t (g x) := fun j hj => by rw [Finset.mem_singleton.mp hj]; exact takes
  have whole : Evolves (law f R) U fun _ => push hand (fun i => beside (κ := κ) (if i = k then g else 0)) {k, c} := by
    rw [wide_push kc g, hU]
    exact law_whole (fun _ => g) {k} tk
  clear hU hΦ hk hc
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := happens (fun i => if i = k then g else 0) {k, c} whole norm1 rest never T0 d0
  refine ⟨norm1, rest, half_, J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨h1, h2, h3⟩ := all t t0 tT
  obtain ⟨h4, h5⟩ := h3 (beside p) fun i _ => by rw [hand_take]; exact (beside_put _ _).eq
  refine ⟨h1, h2 _ fun j => ?_, h4.trans half_, ?_⟩
  · rw [wide_drive kc g]
    exact law_matter (fun _ => g) {k} tk (w j)
  · refine le_trans ?_ (h5 c (by simp))
    have b : ‖beside (κ := κ) p‖ ≤ 1 := (beside_norm p).trans small
    have q : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have s : f c * t / 2 = a * t := by rw [fc]; ring
    rw [link, q, s]
    nlinarith [mul_le_mul_of_nonneg_left b d0.le]

end example_

end light

#print axioms tied
#print axioms change
#print axioms way
#print axioms backs
#print axioms happens
#print axioms half
#print axioms take_both
#print axioms both_at
#print axioms both_inner
#print axioms places
#print axioms both_one
#print axioms even_chance
#print axioms connected
#print axioms wide_push
#print axioms wide_drive
#print axioms both_rests
#print axioms swings
end Swings
