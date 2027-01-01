import Swings
import Uneventful

/- **Where light and matter have interaction energy, things happen.** Light and matter are in a state that never changes. By `Swings` the matter changes in the histories at least as much as it is connected with the waves. Here this connection is found: it is the interaction energy itself. So whenever the mean interaction energy of an unchanging state is not zero, the matter moves in its histories. This holds for one state, and for nearly all states with one energy if their interaction energies have one sign. -/
namespace Eventful
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight Atomlight Swings ContinuousLinearMap MeasureTheory
open Histories hiding push
open Accord hiding only

section usual
open Uneventful (Fair state form form_integrable mean_form state_norm state_continuous)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : Measure (ι → ℂ)} [IsProbabilityMeasure ν]

/-- The part of `A` that connects each state of the list with itself. -/
noncomputable def own (u : ι → V) (A : V →L[ℂ] V) : V →L[ℂ] V := ∑ i, (innerSL ℂ (u i)).smulRight (⟪u i, A (u i)⟫_ℂ • u i)

theorem own_at {u : ι → V} (hu : Orthonormal ℂ u) (A : V →L[ℂ] V) (i j : ι) : ⟪u i, own u A (u j)⟫_ℂ = if i = j then ⟪u i, A (u i)⟫_ℂ else 0 := by
  rw [own, ContinuousLinearMap.sum_apply, inner_sum]
  have e : ∀ k, ⟪u i, ((innerSL ℂ (u k)).smulRight (⟪u k, A (u k)⟫_ℂ • u k)) (u j)⟫_ℂ = (if k = j then (1 : ℂ) else 0) * (⟪u k, A (u k)⟫_ℂ * if i = k then 1 else 0) := fun k => by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply, orthonormal_iff_ite.mp hu, inner_smul_right, inner_smul_right, orthonormal_iff_ite.mp hu]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_eq_single j (fun k _ h => by rw [if_neg h, zero_mul]) fun h => absurd (Finset.mem_univ _) h, if_pos rfl, one_mul]
  split
  · next h => rw [h, mul_one]
  · rw [mul_zero]

/-- In a state made from the list, `own` shows the average over the list with the squares of the amplitudes as weights. -/
theorem own_form {u : ι → V} (hu : Orthonormal ℂ u) (A : V →L[ℂ] V) (x : ι → ℂ) : ⟪state u x, own u A (state u x)⟫_ℂ = ∑ i, ((‖x i‖ ^ 2 : ℝ) : ℂ) * ⟪u i, A (u i)⟫_ℂ := by
  rw [form, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ h => by rw [own_at hu, if_neg (Ne.symm h), zero_mul]) fun h => absurd (Finset.mem_univ _) h, own_at hu, if_pos rfl, Complex.conj_mul']
  push_cast
  ring

/-- **What every state of a list shows, nearly all their combinations show as well.** `u` is a list of `D ≥ 2` states at right angles, and in each of them the mean of `A` is at least `m`. Choose the amplitudes evenly. The share of the combinations in which the mean of `A` is `m - η` or less in size is at most `‖A‖ ^ 2 / ((D - 1) η ^ 2)`. -/
theorem usual (h : Fair ν) (two : 2 ≤ Fintype.card ι) {u : ι → V} (hu : Orthonormal ℂ u) (A : V →L[ℂ] V) {m : ℝ} (each : ∀ i, m ≤ (⟪u i, A (u i)⟫_ℂ).re) {η : ℝ} (η0 : 0 < η) :
    ν.real {x | ‖⟪state u x, A (state u x)⟫_ℂ‖ ≤ m - η} ≤ ‖A‖ ^ 2 / ((Fintype.card ι - 1) * η ^ 2) := by
  have D2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
  set B := A - own u A with hB
  have off : ∀ i j, ⟪u i, B (u j)⟫_ℂ = if i = j then 0 else ⟪u i, A (u j)⟫_ℂ := fun i j => by
    rw [hB, ContinuousLinearMap.sub_apply, inner_sub_right, own_at hu]
    split
    · next e => rw [e, sub_self]
    · rw [sub_zero]
  have mean : ∫ x, ‖⟪state u x, B (state u x)⟫_ℂ‖ ^ 2 ∂ν ≤ ‖A‖ ^ 2 / (Fintype.card ι - 1) := by
    have w : ∀ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, B (u p.2)⟫_ℂ‖ ^ 2 * ∫ x, ‖x p.1‖ ^ 2 * ‖x p.2‖ ^ 2 ∂ν ≤ ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 * (1 / (Fintype.card ι * (Fintype.card ι - 1))) := fun p hp => by
      have ne := (Finset.mem_offDiag.mp hp).2.2
      rw [off, if_neg ne]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [le_div_iff₀' (by nlinarith)]
      exact h.few ne
    have total : ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 ≤ Fintype.card ι * ‖A‖ ^ 2 := by
      calc ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 ≤ ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι), ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun p _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩) fun p _ _ => sq_nonneg _
        _ = ∑ j, ∑ i, ‖⟪u i, A (u j)⟫_ℂ‖ ^ 2 := by rw [Finset.sum_product, Finset.sum_comm]
        _ ≤ ∑ _j : ι, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ => (hu.sum_inner_products_le (A (u j))).trans (pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans_eq (by rw [hu.1 j, mul_one])) 2)
        _ = Fintype.card ι * ‖A‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mean_form h u B fun i => by rw [off, if_pos rfl]]
    refine (Finset.sum_le_sum w).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right total (one_div_nonneg.mpr (by nlinarith))).trans_eq ?_
    have : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have sub : ν.real {x | ‖⟪state u x, A (state u x)⟫_ℂ‖ ≤ m - η} ≤ ν.real {x | η ^ 2 ≤ ‖⟪state u x, B (state u x)⟫_ℂ‖ ^ 2} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h.unit] with x hx low
    refine pow_le_pow_left₀ η0.le ?_ 2
    have e : ⟪state u x, B (state u x)⟫_ℂ = ⟪state u x, A (state u x)⟫_ℂ - ∑ i, ((‖x i‖ ^ 2 : ℝ) : ℂ) * ⟪u i, A (u i)⟫_ℂ := by
      rw [hB, ContinuousLinearMap.sub_apply, inner_sub_right, own_form hu]
    have b : m ≤ (∑ i, ((‖x i‖ ^ 2 : ℝ) : ℂ) * ⟪u i, A (u i)⟫_ℂ).re := by
      rw [Complex.re_sum]
      calc m = ∑ i, ‖x i‖ ^ 2 * m := by rw [← Finset.sum_mul, hx, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [Complex.re_ofReal_mul]; exact mul_le_mul_of_nonneg_left (each i) (sq_nonneg _)
    have low' : ‖⟪state u x, A (state u x)⟫_ℂ‖ ≤ m - η := low
    have c := Complex.abs_re_le_norm (⟪state u x, B (state u x)⟫_ℂ)
    have d := (Complex.re_le_norm ⟪state u x, A (state u x)⟫_ℂ)
    rw [e, Complex.sub_re] at c
    rw [e]
    have := neg_abs_le ((⟪state u x, A (state u x)⟫_ℂ).re - (∑ i, ((‖x i‖ ^ 2 : ℝ) : ℂ) * ⟪u i, A (u i)⟫_ℂ).re)
    linarith
  have ch := mul_meas_ge_le_integral_of_nonneg (μ := ν) (Filter.Eventually.of_forall fun x => (sq_nonneg _ : 0 ≤ ‖⟪state u x, B (state u x)⟫_ℂ‖ ^ 2)) (form_integrable h hu B) (η ^ 2)
  refine sub.trans ?_
  rw [← div_div, le_div_iff₀' (by positivity)]
  exact ch.trans mean

end usual

section light
open Stored Waveclocks Overtones Travels Anyroom
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- **Things happen in the histories, also if waves can be empty.** This is `Swings.happens` for a state in which each wave of `s` is empty with a chance of at most `ε ^ 2`. The mixture is the one of `Atomlight.in_light`. -/
theorem moved [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (s : Finset κ) (hU : Evolves (law f R) U fun _ => push hand (fun k => beside (g k)) s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T) (seldom : ∀ k ∈ s, 1 - ε ^ 2 ≤ ‖hand k Φ‖ ^ 2) {x : ℝ} (x0 : 0 < x) {G y : ℝ} (hG : G = ∑ k ∈ s, ‖g k‖) (hy : y = x + 2 * (T * (G * ε))) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive g (fun k => -f k) s (w j))) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * (2 * G * y)) ^ 2) ∧
      ∀ P : Field κ W →L[ℂ] Field κ W, (∀ k ∈ s, P * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * P) →
        ‖∑ j, ⟪U t (χ j), P (U t (χ j))⟫_ℂ - ⟪Φ, P Φ⟫_ℂ‖ ≤ 2 * (T * (G * ε)) * ‖P‖ ∧
        ∀ k ∈ s, ‖⟪hand k Φ, P Φ⟫_ℂ‖ * (2 * |Real.sin (f k * t / 2)|) - 2 * ((y + 2 * (T * (G * ε))) * ‖P‖) ≤ ∑ j, ‖⟪U t (χ j), P (U t (χ j))⟫_ℂ - ⟪U 0 (χ j), P (U 0 (χ j))⟫_ℂ‖ := by
  have G0 : 0 ≤ G := by rw [hG]; exact Finset.sum_nonneg fun k _ => norm_nonneg _
  have ν0 : 0 ≤ 2 * (T * (G * ε)) := by positivity
  have y0 : 0 ≤ y := by rw [hy]; positivity
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := in_light g s hU one rest e0 T0 seldom x0 hG hy
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨a, m, l⟩ := all t t0 tT
  obtain ⟨a', m', -⟩ := all 0 le_rfl T0
  refine ⟨a, l, fun P hP => ⟨m P hP, fun k hk => ?_⟩⟩
  have com : ∀ i ∈ s, (adjoint (hand (W := W) k) * P) * adjoint (hand (W := W) i) = adjoint (hand (W := W) i) * (adjoint (hand (W := W) k) * P) := fun i hi => by
    rw [mul_assoc, hP i hi, ← mul_assoc, ← backs i k, mul_assoc]
  have nP : ‖adjoint (hand (W := W) k) * P‖ ≤ ‖P‖ := by
    refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact swap_small _ _
  have c := (m _ com).trans (mul_le_mul_of_nonneg_left nP ν0)
  have c' := (m' _ com).trans (mul_le_mul_of_nonneg_left nP ν0)
  simp only [ContinuousLinearMap.mul_apply] at c c'
  have z : ∀ j, w j k * turn (-f k * 0) = w j k := fun j => by rw [mul_zero]; simp [turn]
  have b0 := a' k hk
  simp only [z] at b0
  have r := change (V := Field κ W) (P := P) (p := ‖P‖) (by simpa only [LinearIsometryEquiv.norm_map] using sum) (by simpa only [LinearIsometryEquiv.norm_map] using sum) (fun j => w1 j k) (turn_norm _) y0 le_rfl b0 (a k hk) c' c
  rw [adjoint_inner_right, way, neg_mul, neg_div, Real.sin_neg, abs_neg, ← add_mul] at r
  exact r

/-- **The interaction energy is the connection between matter and waves.** The matter answers to the wave `k` with the operator `g k`. The mean interaction energy is twice the real part of the connections of `g k`, reversed, with the hands. -/
theorem parts (g : κ → W →L[ℂ] W) (s : Finset κ) (Φ : Field κ W) : ⟪Φ, push hand (fun k => beside (κ := κ) (g k)) s Φ⟫_ℂ = ∑ k ∈ s, ((2 * (⟪hand k Φ, beside (adjoint (g k)) Φ⟫_ℂ).re : ℝ) : ℂ) := by
  rw [push, ContinuousLinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have a : ⟪Φ, adjoint (beside (κ := κ) (g k) * hand (W := W) k) Φ⟫_ℂ = ⟪hand k Φ, beside (adjoint (g k)) Φ⟫_ℂ := by
    rw [adjoint_inner_right, ContinuousLinearMap.mul_apply, ← beside_star, adjoint_inner_right]
  have b : ⟪Φ, (beside (κ := κ) (g k) * hand (W := W) k) Φ⟫_ℂ = conj ⟪hand k Φ, beside (adjoint (g k)) Φ⟫_ℂ := by
    rw [← a, adjoint_inner_right, inner_conj_symm]
  rw [ContinuousLinearMap.add_apply, inner_add_right, a, b, add_comm, Complex.add_conj]

theorem parts_le (g : κ → W →L[ℂ] W) (s : Finset κ) (Φ : Field κ W) : ‖⟪Φ, push hand (fun k => beside (κ := κ) (g k)) s Φ⟫_ℂ‖ ≤ ∑ k ∈ s, 2 * ‖⟪hand k Φ, beside (adjoint (g k)) Φ⟫_ℂ‖ := by
  rw [parts]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two

/-- **The matter moves in the state `Φ`, at least as much as belongs to the energy `I`.** For every stretch of time `T` and every small `δ` there is a finite mixture of histories `χ j`. For everything about the matter it shows at every time exactly what `Φ` shows. In each history the waves go on, and the matter obeys Schrödinger's equation with this classical wave. The quantity that changes is the one with which the matter answers to the wave `k`, the operator `g k` reversed. For an atom it is the dipole. Take a time `t` at which every used wave has gone some way: `σ ≤ |sin (f k t / 2)|`. Then the changes of these quantities since the time `0`, in all histories together, are at least `σ I`, up to `δ`. -/
def Moves (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (s : Finset κ) (I : ℝ) (Φ : Field κ W) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ δ : ℝ, 0 < δ → ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
    (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ δ ^ 2) ∧
    (∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive g (fun k => -f k) s (w j))) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ δ ^ 2) ∧
    (∀ B : W →L[ℂ] W, ∑ j, ⟪U t (χ j), beside B (U t (χ j))⟫_ℂ = ⟪Φ, beside B Φ⟫_ℂ) ∧
    ∀ σ : ℝ, 0 ≤ σ → (∀ k ∈ s, σ ≤ |Real.sin (f k * t / 2)|) →
      σ * I - δ ≤ ∑ k ∈ s, ∑ j, ‖⟪U t (χ j), beside (adjoint (g k)) (U t (χ j))⟫_ℂ - ⟪U 0 (χ j), beside (adjoint (g k)) (U 0 (χ j))⟫_ℂ‖

/-- Less is moved as well. -/
theorem Moves.less {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W} {s : Finset κ} {I I' : ℝ} {Φ : Field κ W} (h : Moves f R U g s I Φ) (le : I' ≤ I) : Moves f R U g s I' Φ := fun T T0 δ d0 => by
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := h T T0 δ d0
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨a, b, c, d⟩ := all t t0 tT
  exact ⟨a, b, c, fun σ s0 hs => (sub_le_sub_right (mul_le_mul_of_nonneg_left le s0) _).trans (d σ s0 hs)⟩

/-- **Where there is interaction energy, things happen.** Light and matter act on each other. They have one law `U`, and the energy between them does not depend on time. Their state `Φ` never changes, and the waves of `s` are never empty. The matter can be anything. Then the matter moves in the histories of `Φ`, at least as much as belongs to the mean interaction energy of `Φ`. Nothing else is asked of the state. -/
theorem moves [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (s : Finset κ) (hU : Evolves (law f R) U fun _ => push hand (fun k => beside (g k)) s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (never : ∀ k ∈ s, ‖hand k Φ‖ = 1) : Moves f R U g s ‖⟪Φ, push hand (fun k => beside (κ := κ) (g k)) s Φ⟫_ℂ‖ Φ := fun T T0 δ d0 => by
  have G0 : 0 ≤ ∑ k ∈ s, ‖g k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  have p : 0 < 2 * ∑ k ∈ s, ‖g k‖ + 1 := by positivity
  have d1 : 0 < δ / (2 * ∑ k ∈ s, ‖g k‖ + 1) := div_pos d0 p
  have le : δ / (2 * ∑ k ∈ s, ‖g k‖ + 1) ≤ δ := div_le_self d0.le (by linarith)
  have small : 2 * (δ / (2 * ∑ k ∈ s, ‖g k‖ + 1)) * ∑ k ∈ s, ‖g k‖ ≤ δ := by
    rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ p]
    nlinarith
  generalize δ / (2 * ∑ k ∈ s, ‖g k‖ + 1) = d at d1 le small
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := happens g s hU one rest never T0 d1
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨a, l, h⟩ := all t t0 tT
  have com : ∀ (B : W →L[ℂ] W), ∀ k ∈ s, beside (κ := κ) B * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * beside B := fun B k _ => by rw [hand_take]; exact (beside_put _ _).eq
  have sq : d ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ d1.le le 2
  refine ⟨fun k hk => (a k hk).trans sq, fun m hm => (l m hm).trans sq, fun B => (h _ (com B)).1, fun σ s0 hs => ?_⟩
  have each : ∀ k ∈ s, σ * (2 * ‖⟪hand k Φ, beside (adjoint (g k)) Φ⟫_ℂ‖) - 2 * d * ‖g k‖ ≤ ∑ j, ‖⟪U t (χ j), beside (adjoint (g k)) (U t (χ j))⟫_ℂ - ⟪U 0 (χ j), beside (adjoint (g k)) (U 0 (χ j))⟫_ℂ‖ := fun k hk => by
    refine le_trans ?_ ((h _ (com (adjoint (g k)))).2 k hk)
    have n : ‖beside (κ := κ) (adjoint (g k))‖ ≤ ‖g k‖ := (beside_norm _).trans_eq (LinearIsometryEquiv.norm_map _ _)
    have m1 := mul_le_mul_of_nonneg_left (hs k hk) (norm_nonneg ⟪hand k Φ, beside (adjoint (g k)) Φ⟫_ℂ)
    have m2 := mul_le_mul_of_nonneg_left n d1.le
    linarith
  refine le_trans ?_ (Finset.sum_le_sum each)
  have q := mul_le_mul_of_nonneg_left (parts_le g s Φ) s0
  rw [Finset.mul_sum] at q small
  rw [Finset.sum_sub_distrib]
  exact sub_le_sub q small

/-- **In nearly all states with one energy, things happen.** `u` is a list of `D ≥ 2` states of light and matter at right angles. None of them ever changes, they have one energy, and the waves of `s` are never empty in them. In each of them the mean interaction energy is at least `I`. Take all combinations of these states of length one, with the average that prefers none. The share of the combinations in which the matter does not move, as much as belongs to the energy `I - η`, is at most `‖push‖ ^ 2 / ((D - 1) η ^ 2)`. Here `push` is the operator of the interaction energy. -/
theorem typical [DecidableEq κ] {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (s : Finset κ) (hU : Evolves (law f R) U fun _ => push hand (fun k => beside (g k)) s) {u : ι → Field κ W} (hu : Orthonormal ℂ u) (two : 2 ≤ Fintype.card ι) {p : ℝ → ℂ} (rest : ∀ t i, U t (u i) = p t • u i) (never : ∀ k ∈ s, ∀ i, ‖hand k (u i)‖ = 1) {I : ℝ} (each : ∀ i, I ≤ (⟪u i, push hand (fun k => beside (κ := κ) (g k)) s (u i)⟫_ℂ).re) {η : ℝ} (η0 : 0 < η) {ψ : EuclideanSpace ℂ ι} (one : ‖ψ‖ = 1) :
    (Uneventful.haar ι ψ).real {x | ¬ Moves f R U g s (I - η) (Uneventful.state u x)} ≤ ‖push hand (fun k => beside (κ := κ) (g k)) s‖ ^ 2 / ((Fintype.card ι - 1) * η ^ 2) := by
  have fair := Uneventful.haar_fair one
  have : IsProbabilityMeasure (Uneventful.haar ι ψ) := inferInstance
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (usual fair two hu (push hand (fun k => beside (κ := κ) (g k)) s) each η0)
  filter_upwards [fair.unit] with x hx bad
  by_contra c
  have c' : I - η < ‖⟪Uneventful.state u x, push hand (fun k => beside (κ := κ) (g k)) s (Uneventful.state u x)⟫_ℂ‖ := not_le.mp c
  have n1 : ‖Uneventful.state u x‖ = 1 := by
    have := Uneventful.state_norm hu x
    rw [hx] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  refine bad ((moves g s hU n1 (fun t => ⟨p t, Uneventful.state_rest (U := U t) (rest t) x⟩) fun k hk => ?_).less c'.le)
  -- a hand that loses nothing in each state of the list loses nothing in their combinations
  have w : ∀ i, u i = adjoint (hand (W := W) k) (hand (W := W) k (u i)) := fun i => by
    have a := Counters.poor_norm (Finsupp.single k 1) (u i)
    rw [← hand_take, never k hk i, hu.1 i, sub_self] at a
    exact Counters.whole k (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp a))
  have e : adjoint (hand (W := W) k) (hand (W := W) k (Uneventful.state u x)) = Uneventful.state u x := by
    rw [Uneventful.state, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ← w i]
  have := put_norm (Finsupp.single k 1) (hand (W := W) k (Uneventful.state u x))
  rw [← hand_take, e, n1] at this
  exact this.symm

/-- **The dipole of an atom moves in every state of this kind.** The atom has two levels and exchanges quanta with the wave `k`, with the strength `a`. The field has any number of other waves. Take any combination `Φ` of states in which atom and wave share one quantum, with any quanta in all waves and with one total energy. All of these states never change. In every one of them the dipole of the atom moves with the light, at least as much as belongs to the energy `a`. No state is an exception. -/
theorem atoms [DecidableEq κ] {up low : W} {g : W →L[ℂ] W} {k : κ} {a e : ℝ} (g1 : g low = (a : ℂ) • up) (g2 : g up = 0) (g3 : adjoint g up = (a : ℂ) • low) (g4 : adjoint g low = 0) (r1 : ∀ t, R t up = turn (-(e + f k) * t) • up) (r2 : ∀ t, R t low = turn (-e * t) • low) (takes : ∀ t x, g (R t x) = turn (f k * t) • R t (g x))
    {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (hU : U = after (law f R) (push_sym hand (fun _ => beside (κ := κ) g) {k})) {ι : Type*} [Fintype ι] (n : ι → κ →₀ ℕ) {E : ℝ} (same_ : ∀ i, energy f (n i) = E) (x : ι → ℂ) {Φ : Field κ W} (hΦ : Φ = ∑ i, x i • shared up low k (n i + Finsupp.single k 1)) (one : ‖Φ‖ = 1) :
    (∀ t, ∃ q : ℂ, U t Φ = q • Φ) ∧ Moves f R U (fun _ => g) {k} |a| Φ := by
  have rest : ∀ t, ∃ q : ℂ, U t Φ = q • Φ := fun t => by
    refine ⟨turn (-(a + (E + f k) + e + f k) * t), ?_⟩
    rw [hU, hΦ, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, shared_rests g1 g2 g3 g4 r1 r2, energy_add, energy_one, Nat.cast_one, one_mul, same_ i, smul_comm]
  have sharp : push hand (fun _ => beside (κ := κ) g) {k} Φ = (a : ℂ) • Φ := by
    rw [hΦ, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, shared_sharp g1 g2 g3 g4, smul_comm]
  have never : ‖hand k Φ‖ = 1 := by
    have w : adjoint (hand (W := W) k) (hand (W := W) k Φ) = Φ := by
      rw [hΦ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have b : Counters.poor (Finsupp.single k 1) (shared up low k (n i + Finsupp.single k 1)) = 0 := by
        have c : shared up low k (n i + Finsupp.single k 1) = adjoint (take (W := W) (Finsupp.single k 1)) (shared up low k (n i)) := by
          rw [shared, shared, map_smul, map_add, put_only, put_only, add_right_comm]
        rw [c]
        exact Counters.poor_none le_rfl _
      rw [map_smul, map_smul, ← Counters.whole k b]
    have := put_norm (Finsupp.single k 1) (hand (W := W) k Φ)
    rw [← hand_take, w, one] at this
    exact this.symm
  have tk : ∀ j ∈ ({k} : Finset κ), ∀ t x, g (R t x) = turn (f j * t) • R t (g x) := fun j hj => by rw [Finset.mem_singleton.mp hj]; exact takes
  have whole : Evolves (law f R) U fun _ => push hand (fun _ => beside g) {k} := by rw [hU]; exact law_whole (fun _ => g) {k} tk
  refine ⟨rest, (moves (fun _ => g) {k} whole one rest fun j hj => by rw [Finset.mem_singleton.mp hj]; exact never).less (le_of_eq ?_)⟩
  rw [sharp, inner_smul_right, inner_self_eq_norm_sq_to_K, one]
  simp

end light

#print axioms own_at
#print axioms own_form
#print axioms usual
#print axioms moved
#print axioms parts
#print axioms parts_le
#print axioms Moves.less
#print axioms moves
#print axioms typical
#print axioms atoms
end Eventful
