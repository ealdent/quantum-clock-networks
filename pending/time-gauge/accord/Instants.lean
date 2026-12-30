import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.RingTheory.RootsOfUnity.Complex

/- **A state in which nothing changes is a sum of moments.** `M` is an operator of size at most one, the hand. It turns under every movement of the whole, so the states `Ψ`, `M Ψ`, `M² Ψ`, … have different energies and are orthogonal. If `M Ψ` is not too small, then `Ψ` is exactly an equal sum of `K` states that can be told apart perfectly, and in each of them the hand points at another mark of the dial. How many marks are possible depends on how close `M` is to an ordinary number, which the size `κ` measures. -/
namespace Instants
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : V →L[ℂ] V) (Ψ : V)

/-- The state after `l` steps of the hand operator, with length one. -/
noncomputable def rung (l : ℕ) : V := ((‖(M ^ l) Ψ‖⁻¹ : ℝ) : ℂ) • (M ^ l) Ψ

/-- The state of the whole at the moment when the hand points at `z`. -/
noncomputable def instant (K : ℕ) (z : ℂ) : V := (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj z ^ l • rung M Ψ l

/-- The `K` marks of the dial are the powers of this number. -/
noncomputable def mark (K : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / K)

theorem mark_norm (K : ℕ) : ‖mark K‖ = 1 := by
  rw [mark, show (2 * Real.pi * Complex.I / K : ℂ) = ((2 * Real.pi / K : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Different moments of the hand operator are orthogonal. -/
def Turns : Prop := ∀ l k : ℕ, l ≠ k → ⟪(M ^ l) Ψ, (M ^ k) Ψ⟫_ℂ = 0

variable {M Ψ}

section sizes
variable [CompleteSpace V]
open ContinuousLinearMap

/-- The states do not shrink faster from step to step than at the first step, up to `κ` for each step. -/
theorem keeps (hΨ : ‖Ψ‖ = 1) {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ Φ, ‖adjoint M Φ‖ ^ 2 ≤ ‖M Φ‖ ^ 2 + κ * ‖Φ‖ ^ 2) (l : ℕ) :
    (‖M Ψ‖ ^ 2 - l * κ) * ‖(M ^ l) Ψ‖ ^ 2 ≤ ‖(M ^ (l + 1)) Ψ‖ ^ 2 := by
  induction l with
  | zero => simp [hΨ]
  | succ l ih =>
    set p := ‖(M ^ l) Ψ‖ ^ 2 with hp
    set q := ‖(M ^ (l + 1)) Ψ‖ ^ 2 with hq
    set r := ‖(M ^ (l + 1 + 1)) Ψ‖ ^ 2 with hr
    have p0 : 0 ≤ p := by positivity
    have q0 : 0 ≤ q := by positivity
    have r0 : 0 ≤ r := by positivity
    have s1 : ∀ n, (M ^ (n + 1)) Ψ = M ((M ^ n) Ψ) := fun n => by rw [pow_succ']; rfl
    have key : q ^ 2 ≤ p * (r + κ * q) := by
      have e : q ≤ ‖adjoint M ((M ^ (l + 1)) Ψ)‖ * ‖(M ^ l) Ψ‖ := by
        have : ⟪(M ^ (l + 1)) Ψ, (M ^ (l + 1)) Ψ⟫_ℂ = ⟪adjoint M ((M ^ (l + 1)) Ψ), (M ^ l) Ψ⟫_ℂ := by
          rw [adjoint_inner_left, ← s1]
        have n := norm_inner_le_norm (𝕜 := ℂ) (adjoint M ((M ^ (l + 1)) Ψ)) ((M ^ l) Ψ)
        rw [← this, inner_self_eq_norm_sq_to_K] at n
        simpa using n
      calc q ^ 2 ≤ (‖adjoint M ((M ^ (l + 1)) Ψ)‖ * ‖(M ^ l) Ψ‖) ^ 2 := by gcongr
        _ = p * ‖adjoint M ((M ^ (l + 1)) Ψ)‖ ^ 2 := by rw [mul_pow, mul_comm]
        _ ≤ p * (r + κ * q) := by
          have := h ((M ^ (l + 1)) Ψ)
          rw [← s1] at this
          gcongr
    push_cast
    rcases eq_or_lt_of_le q0 with z | z
    · rw [← z, mul_zero]; exact r0
    rcases le_or_gt (‖M Ψ‖ ^ 2 - l * κ) 0 with w | w
    · have : (‖M Ψ‖ ^ 2 - (l + 1) * κ) ≤ 0 := by linarith
      exact (mul_nonpos_of_nonpos_of_nonneg this q0).trans r0
    · have a1 : (‖M Ψ‖ ^ 2 - l * κ) * q ^ 2 ≤ q * (r + κ * q) :=
        calc (‖M Ψ‖ ^ 2 - l * κ) * q ^ 2 ≤ (‖M Ψ‖ ^ 2 - l * κ) * (p * (r + κ * q)) := by gcongr
          _ = ((‖M Ψ‖ ^ 2 - l * κ) * p) * (r + κ * q) := by ring
          _ ≤ q * (r + κ * q) := by gcongr
      have a2 : q * ((‖M Ψ‖ ^ 2 - l * κ) * q) ≤ q * (r + κ * q) := by linarith [a1, show q * ((‖M Ψ‖ ^ 2 - l * κ) * q) = (‖M Ψ‖ ^ 2 - l * κ) * q ^ 2 by ring]
      have a3 := le_of_mul_le_mul_left a2 z
      linarith

theorem lives (hΨ : ‖Ψ‖ = 1) {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ Φ, ‖adjoint M Φ‖ ^ 2 ≤ ‖M Φ‖ ^ 2 + κ * ‖Φ‖ ^ 2) {K : ℕ} (hK : (K - 1 : ℝ) * κ < ‖M Ψ‖ ^ 2) {l : ℕ} (hl : l < K) :
    0 < ‖(M ^ l) Ψ‖ := by
  induction l with
  | zero => simp [hΨ]
  | succ l ih =>
    have p := ih (by omega)
    have k := keeps hΨ hκ h l
    have : (l : ℝ) * κ ≤ (K - 1) * κ := by
      gcongr
      have : ((l + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hl.le
      push_cast at this
      linarith
    have q : 0 < ‖(M ^ (l + 1)) Ψ‖ ^ 2 := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) k
    exact lt_of_le_of_ne (norm_nonneg _) fun z => by rw [← z] at q; simp at q
end sizes

theorem rung_norm {l : ℕ} (h : 0 < ‖(M ^ l) Ψ‖) : ‖rung M Ψ l‖ = 1 := by
  rw [rung, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']

theorem rung_orth (ht : Turns M Ψ) {l k : ℕ} (h : l ≠ k) : ⟪rung M Ψ l, rung M Ψ k⟫_ℂ = 0 := by
  rw [rung, rung, inner_smul_left, inner_smul_right, ht l k h, mul_zero, mul_zero]

theorem rung_inner (ht : Turns M Ψ) {K l k : ℕ} (hl : l < K) (h : ∀ n < K, 0 < ‖(M ^ n) Ψ‖) : ⟪rung M Ψ l, rung M Ψ k⟫_ℂ = if l = k then 1 else 0 := by
  split_ifs with e
  · rw [← e, inner_self_eq_norm_sq_to_K, rung_norm (h l hl)]
    simp
  · exact rung_orth ht e

/-- The hand operator takes one step to the next. -/
theorem rung_step {l : ℕ} (h : 0 < ‖(M ^ (l + 1)) Ψ‖) : M (rung M Ψ l) = ((‖(M ^ (l + 1)) Ψ‖ / ‖(M ^ l) Ψ‖ : ℝ) : ℂ) • rung M Ψ (l + 1) := by
  have s : (M ^ (l + 1)) Ψ = M ((M ^ l) Ψ) := by rw [pow_succ']; rfl
  rw [rung, rung, map_smul, ← s, smul_smul, ← Complex.ofReal_mul]
  congr 2
  field_simp

theorem instant_inner (ht : Turns M Ψ) {K : ℕ} (h : ∀ n < K, 0 < ‖(M ^ n) Ψ‖) (z w : ℂ) :
    ⟪instant M Ψ K z, instant M Ψ K w⟫_ℂ = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, (z * conj w) ^ l := by
  rw [instant, instant, inner_smul_left, inner_smul_right, sum_inner]
  have : ∀ l ∈ Finset.range K, ⟪conj z ^ l • rung M Ψ l, ∑ k ∈ Finset.range K, conj w ^ k • rung M Ψ k⟫_ℂ = (z * conj w) ^ l := fun l hl => by
    rw [inner_sum, Finset.sum_eq_single l]
    · rw [inner_smul_left, inner_smul_right, rung_inner ht (Finset.mem_range.mp hl) h, if_pos rfl]
      simp [mul_pow]
    · intro k _ hk
      rw [inner_smul_left, inner_smul_right, rung_orth ht hk.symm, mul_zero, mul_zero]
    · exact fun k => absurd hl k
  rw [Finset.sum_congr rfl this, ← mul_assoc]
  congr 1
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]
  push_cast
  rfl

/-- The powers of a mark add up to zero around the dial. -/
theorem around {K : ℕ} {x : ℂ} (h1 : x ≠ 1) (hK : x ^ K = 1) : ∑ l ∈ Finset.range K, x ^ l = 0 := by
  have := geom_sum_mul x K
  rw [hK, sub_self] at this
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h1)

theorem mark_prim {K : ℕ} (hK : K ≠ 0) : IsPrimitiveRoot (mark K) K := Complex.isPrimitiveRoot_exp K hK

theorem mark_conj (K : ℕ) (n : ℕ) : mark K ^ n * conj (mark K ^ n) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, mark_norm]
  simp

/-- The moments at the marks of the dial can be told apart perfectly. -/
theorem apart (ht : Turns M Ψ) {K : ℕ} (hK : K ≠ 0) (h : ∀ n < K, 0 < ‖(M ^ n) Ψ‖) : Orthonormal ℂ fun k : Fin K => instant M Ψ K (mark K ^ (k : ℕ)) := by
  have c : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  rw [orthonormal_iff_ite]
  intro i j
  rw [instant_inner ht h]
  split_ifs with e
  · rw [e, mark_conj]
    simp [c]
  · rw [around, mul_zero]
    · intro k
      apply e
      apply Fin.ext
      refine (mark_prim hK).pow_inj i.2 j.2 ?_
      have m := mark_conj K j
      calc mark K ^ (i : ℕ) = mark K ^ (i : ℕ) * (mark K ^ (j : ℕ) * conj (mark K ^ (j : ℕ))) := by rw [m, mul_one]
        _ = (mark K ^ (i : ℕ) * conj (mark K ^ (j : ℕ))) * mark K ^ (j : ℕ) := by ring
        _ = mark K ^ (j : ℕ) := by rw [k, one_mul]
    · have p : mark K ^ K = 1 := (mark_prim hK).pow_eq_one
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm _ K, mul_comm _ K, pow_mul, pow_mul, p]
      simp

/-- **The state is the sum of its moments.** -/
theorem whole (hΨ : ‖Ψ‖ = 1) {K : ℕ} (hK : K ≠ 0) : Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, instant M Ψ K (mark K ^ (k : ℕ)) := by
  have c : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  simp only [instant]
  rw [← Finset.smul_sum, Finset.sum_comm, smul_smul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]
  rw [Finset.sum_eq_single 0]
  · simp [rung, hΨ, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ, c]
  · intro l hl h0
    rw [← Finset.sum_smul]
    have : ∑ k : Fin K, conj (mark K ^ (k : ℕ)) ^ l = conj (∑ k ∈ Finset.range K, (mark K ^ l) ^ k) := by
      rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun k => conj ((mark K ^ l) ^ k))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [this, around, map_zero, zero_smul]
    · exact (mark_prim hK).pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.mp hl)
    · rw [← pow_mul, mul_comm, pow_mul, (mark_prim hK).pow_eq_one, one_pow]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hK)) h

/-- How long the hand is in each moment. -/
noncomputable def length (M : V →L[ℂ] V) (Ψ : V) (K : ℕ) : ℝ := (K : ℝ)⁻¹ * ∑ l ∈ Finset.range (K - 1), ‖(M ^ (l + 1)) Ψ‖ / ‖(M ^ l) Ψ‖

/-- **At the moment `z` the hand points at `z`.** -/
theorem points (ht : Turns M Ψ) {K : ℕ} (hK : K ≠ 0) (h : ∀ n < K, 0 < ‖(M ^ n) Ψ‖) {z : ℂ} (hz : ‖z‖ = 1) :
    ⟪instant M Ψ K z, M (instant M Ψ K z)⟫_ℂ = length M Ψ K * z := by
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have e : M (instant M Ψ K z) = (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj z ^ l • M (rung M Ψ l) := by
    rw [instant, map_smul, map_sum]
    simp only [map_smul]
  rw [e, instant, inner_smul_left, inner_smul_right, inner_sum]
  have t : ∀ l ∈ Finset.range (K - 1), ⟪∑ k ∈ Finset.range K, conj z ^ k • rung M Ψ k, conj z ^ l • M (rung M Ψ l)⟫_ℂ = ((‖(M ^ (l + 1)) Ψ‖ / ‖(M ^ l) Ψ‖ : ℝ) : ℂ) * z := fun l hl => by
    have hl' : l + 1 < K := by have := Finset.mem_range.mp hl; omega
    rw [rung_step (h _ hl'), sum_inner, Finset.sum_eq_single (l + 1)]
    · rw [inner_smul_left, inner_smul_right, inner_smul_right, rung_inner ht hl' h, if_pos rfl, mul_one, map_pow, Complex.conj_conj]
      calc z ^ (l + 1) * (conj z ^ l * ((‖(M ^ (l + 1)) Ψ‖ / ‖(M ^ l) Ψ‖ : ℝ) : ℂ)) = (z * conj z) ^ l * ((‖(M ^ (l + 1)) Ψ‖ / ‖(M ^ l) Ψ‖ : ℝ) : ℂ) * z := by ring
        _ = _ := by rw [zz, one_pow, one_mul]
    · intro k _ hk
      rw [inner_smul_left, inner_smul_right, inner_smul_right, rung_orth ht hk]
      ring
    · exact fun k => absurd (Finset.mem_range.mpr hl') k
  have last : ⟪∑ k ∈ Finset.range K, conj z ^ k • rung M Ψ k, conj z ^ (K - 1) • M (rung M Ψ (K - 1))⟫_ℂ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun k hk => ?_
    have s : M ((M ^ (K - 1)) Ψ) = (M ^ K) Ψ := by
      conv_rhs => rw [show K = K - 1 + 1 by omega, pow_succ']
      rfl
    rw [rung, rung, map_smul, s]
    simp only [inner_smul_left, inner_smul_right]
    rw [ht k K (Finset.mem_range.mp hk).ne]
    ring
  have r : Finset.range K = insert (K - 1) (Finset.range (K - 1)) := by
    conv_lhs => rw [show K = K - 1 + 1 by omega]
    exact Finset.range_add_one
  conv_lhs => rw [show ∑ l ∈ Finset.range K, ⟪∑ k ∈ Finset.range K, conj z ^ k • rung M Ψ k, conj z ^ l • M (rung M Ψ l)⟫_ℂ = ∑ l ∈ Finset.range (K - 1), ((‖(M ^ (l + 1)) Ψ‖ / ‖(M ^ l) Ψ‖ : ℝ) : ℂ) * z by
    rw [← Finset.sum_congr rfl t]
    conv_lhs => rw [show K = K - 1 + 1 by omega, Finset.sum_range_succ]
    rw [show K - 1 + 1 = K by omega, last, add_zero]]
  rw [length, ← Finset.sum_mul, ← mul_assoc, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]
  push_cast
  ring

section main
variable [CompleteSpace V]
open ContinuousLinearMap

/-- The hand is long in every moment. -/
theorem long (hΨ : ‖Ψ‖ = 1) {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ Φ, ‖adjoint M Φ‖ ^ 2 ≤ ‖M Φ‖ ^ 2 + κ * ‖Φ‖ ^ 2) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) * κ < ‖M Ψ‖ ^ 2) :
    (1 - 1 / K) * √(‖M Ψ‖ ^ 2 - (K - 1) * κ) ≤ length M Ψ K := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have t : ∀ l ∈ Finset.range (K - 1), √(‖M Ψ‖ ^ 2 - (K - 1) * κ) ≤ ‖(M ^ (l + 1)) Ψ‖ / ‖(M ^ l) Ψ‖ := fun l hl => by
    have hl' : l + 1 < K := by have := Finset.mem_range.mp hl; omega
    have p := lives hΨ hκ h hc (show l < K by omega)
    rw [le_div_iff₀ p]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    refine le_trans ?_ (keeps hΨ hκ h l)
    have : (l : ℝ) * κ ≤ (K - 1) * κ := by
      gcongr
      have : ((l + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hl'.le
      push_cast at this
      linarith
    gcongr
  have s := Finset.sum_le_sum t
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hK), Nat.cast_one] at s
  rw [length]
  calc (1 - 1 / (K : ℝ)) * √(‖M Ψ‖ ^ 2 - (K - 1) * κ) = (K : ℝ)⁻¹ * ((K - 1) * √(‖M Ψ‖ ^ 2 - (K - 1) * κ)) := by field_simp
    _ ≤ _ := by gcongr

/-- **From one state without change to `K` moments.** If the hand takes the state to something longer than `√((K - 1) κ)`, then the state is an equal sum of `K` states that can be told apart perfectly. In the moment `z` the hand points at `z`, with the same length in all moments. -/
theorem moments (hΨ : ‖Ψ‖ = 1) (ht : Turns M Ψ) {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ Φ, ‖adjoint M Φ‖ ^ 2 ≤ ‖M Φ‖ ^ 2 + κ * ‖Φ‖ ^ 2) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) * κ < ‖M Ψ‖ ^ 2) :
    Orthonormal ℂ (fun k : Fin K => instant M Ψ K (mark K ^ (k : ℕ))) ∧ Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, instant M Ψ K (mark K ^ (k : ℕ)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ⟪instant M Ψ K z, M (instant M Ψ K z)⟫_ℂ = length M Ψ K * z) ∧ (1 - 1 / K) * √(‖M Ψ‖ ^ 2 - (K - 1) * κ) ≤ length M Ψ K :=
  have l : ∀ n < K, 0 < ‖(M ^ n) Ψ‖ := fun _ hn => lives hΨ hκ h hc hn
  ⟨apart ht hK l, whole hΨ hK, fun _ hz => points ht hK l hz, long hΨ hκ h hK hc⟩
end main

/-- **The moments follow each other by the law of the whole.** A movement `U` of the whole under which the state does not change, up to a phase `p`, and which turns the hand by `u`, takes the moment `z` to the moment `u z`. -/
theorem follows {U : V →L[ℂ] V} {u p : ℂ} (hu : ‖u‖ = 1) (h : ∀ v, M (U v) = u • U (M v)) (hp : U Ψ = p • Ψ) (K : ℕ) (z : ℂ) :
    U (instant M Ψ K z) = p • instant M Ψ K (u * z) := by
  have uu : conj u * u = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have h' : ∀ v, U (M v) = conj u • M (U v) := fun v => by rw [h, smul_smul, uu, one_smul]
  have e : ∀ l : ℕ, U ((M ^ l) Ψ) = (p * conj u ^ l) • (M ^ l) Ψ := fun l => by
    induction l with
    | zero => simpa using hp
    | succ l ih =>
      have s : (M ^ (l + 1)) Ψ = M ((M ^ l) Ψ) := by rw [pow_succ']; rfl
      rw [s, h', ih, map_smul, smul_smul]
      congr 1
      ring
  have k : U (∑ l ∈ Finset.range K, conj z ^ l • rung M Ψ l) = p • ∑ l ∈ Finset.range K, conj (u * z) ^ l • rung M Ψ l := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, rung, map_smul, e, smul_smul, smul_smul, smul_smul, smul_smul, map_mul, mul_pow]
    congr 1
    ring
  rw [instant, instant, map_smul, k, smul_comm]

#print axioms mark_norm
#print axioms keeps
#print axioms lives
#print axioms rung_norm
#print axioms rung_orth
#print axioms rung_inner
#print axioms rung_step
#print axioms instant_inner
#print axioms around
#print axioms mark_prim
#print axioms mark_conj
#print axioms apart
#print axioms whole
#print axioms points
#print axioms long
#print axioms moments
#print axioms follows
end Instants

#print axioms Instants.keeps
#print axioms Instants.lives
#print axioms Instants.apart
#print axioms Instants.whole
#print axioms Instants.points
#print axioms Instants.long
#print axioms Instants.moments
#print axioms Instants.follows
