import Strength

/- **What the histories show at the start.** `Strength` says that the mixture of histories shows what the state shows, for operators that leave the reversed hands of the waves alone. The strength of a wave is not such an operator: it changes a little when a quantum is put in. Here the same histories are taken once more, and one conclusion is added: at the time zero the mixture shows what the state shows for every operator that nearly leaves the reversed hands alone. The error is the size of the commutator. The proofs of `Strong.mixed_near`, `Strong.unchanging_near` and `Strong.matter_near` are those of `Strong.mixed`, `Strong.unchanging` and `Strong.matter` in `Strength`, with this one conclusion more. -/
namespace Nearlykept
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Allwaves Inlight ContinuousLinearMap Strength
open Anyroom (mink minks turn_conj reverse)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} {J : Type*} [Fintype J] {A : Type*} [Fintype A] {L : ℕ}

section amounts
omit [CompleteSpace V]

/-- If in the history `j` the operator `r` is the number `ρ j` up to `z`, the mean of these numbers is the mean of `r` up to `z`. -/
theorem mean_near {χ : J → V} (sum : ∑ j, ‖χ j‖ ^ 2 = 1) (r : V →L[ℂ] V) {ρ : J → ℝ} {z δ : ℝ} (z0 : 0 ≤ z) (near : ∑ j, ‖r (χ j) - (ρ j : ℂ) • χ j‖ ^ 2 ≤ z ^ 2) {c : ℂ} (shown : ‖∑ j, ⟪χ j, r (χ j)⟫_ℂ - c‖ ≤ δ) :
    |∑ j, ρ j * ‖χ j‖ ^ 2 - c.re| ≤ z + δ := by
  have e : ∑ j, ⟪χ j, r (χ j) - (ρ j : ℂ) • χ j⟫_ℂ = ∑ j, ⟪χ j, r (χ j)⟫_ℂ - ((∑ j, ρ j * ‖χ j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sub_right, inner_smul_right, sq_inner]
    push_cast
    rfl
  have a : ‖∑ j, ⟪χ j, r (χ j)⟫_ℂ - ((∑ j, ρ j * ‖χ j‖ ^ 2 : ℝ) : ℂ)‖ ≤ z := by
    rw [← e]
    refine (norm_sum_le_of_le _ fun j _ => norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
    exact (cs zero_le_one z0 (by rw [sum, one_pow]) near).trans_eq (one_mul z)
  have b : ‖((∑ j, ρ j * ‖χ j‖ ^ 2 : ℝ) : ℂ) - c‖ ≤ z + δ := by
    rw [norm_sub_rev] at a
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a shown)
  have d := (Complex.abs_re_le_norm _).trans b
  rwa [Complex.sub_re, Complex.ofReal_re] at d

/-- If `r` is the number `ρ` up to `z`, and both are at most one, then `r` applied twice is `ρ ^ 2` up to `2 z`. -/
theorem twice_near {r : V →L[ℂ] V} (small : ‖r‖ ≤ 1) {ρ : ℝ} (ρ1 : |ρ| ≤ 1) (u : V) : ‖(r * r) u - ((ρ ^ 2 : ℝ) : ℂ) • u‖ ≤ 2 * ‖r u - (ρ : ℂ) • u‖ := by
  have e : (r * r) u - ((ρ ^ 2 : ℝ) : ℂ) • u = r (r u - (ρ : ℂ) • u) + (ρ : ℂ) • (r u - (ρ : ℂ) • u) := by
    rw [ContinuousLinearMap.mul_apply, map_sub, map_smul]
    push_cast
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have a := Anyclocks.below small (r u - (ρ : ℂ) • u)
  have b : ‖(ρ : ℂ) • (r u - (ρ : ℂ) • u)‖ ≤ ‖r u - (ρ : ℂ) • u‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ρ1
  linarith

/-- The same as `mean_near` for the squares. -/
theorem mean_twice {χ : J → V} (sum : ∑ j, ‖χ j‖ ^ 2 = 1) {r : V →L[ℂ] V} (small : ‖r‖ ≤ 1) {ρ : J → ℝ} (ρ1 : ∀ j, |ρ j| ≤ 1) {z δ : ℝ} (z0 : 0 ≤ z) (near : ∑ j, ‖r (χ j) - (ρ j : ℂ) • χ j‖ ^ 2 ≤ z ^ 2) {c : ℂ} (shown : ‖∑ j, ⟪χ j, (r * r) (χ j)⟫_ℂ - c‖ ≤ δ) :
    |∑ j, ρ j ^ 2 * ‖χ j‖ ^ 2 - c.re| ≤ 2 * z + δ := by
  refine mean_near sum (r * r) (ρ := fun j => ρ j ^ 2) (by positivity) ?_ shown
  refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (twice_near small (ρ1 j) (χ j)) 2).trans ?_
  simp only [mul_pow]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left near (by positivity)

/-- If `Y` nearly leaves `r` alone, it nearly leaves `r` applied twice alone. -/
theorem slow_twice {Y r : V →L[ℂ] V} (small : ‖r‖ ≤ 1) {δ : ℝ} (h : ‖Y * r - r * Y‖ ≤ δ) : ‖Y * (r * r) - r * r * Y‖ ≤ 2 * δ := by
  have e : Y * (r * r) - r * r * Y = (Y * r - r * Y) * r + r * (Y * r - r * Y) := by noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have a := (norm_mul_le (Y * r - r * Y) r).trans (mul_le_of_le_one_right (norm_nonneg _) small)
  have b := (norm_mul_le r (Y * r - r * Y)).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  linarith

end amounts

section strength
variable {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {b v r : ι → V →L[ℂ] V} {ω : ι → ℝ} {η κ : ℝ} {s : Finset ι} {Φ : V} {q : A → V →L[ℂ] V}

/-- An operator that `Y` nearly leaves alone shows nearly the same after `Y`. -/
theorem after {Y B : V →L[ℂ] V} (iso : adjoint Y * Y = 1) (one : ‖Φ‖ = 1) {δ : ℝ} (h : ‖Y * B - B * Y‖ ≤ δ) : ‖⟪Y Φ, B (Y Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ δ := by
  have e : ⟪Y Φ, B (Y Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ = -⟪Y Φ, (Y * B - B * Y) Φ⟫_ℂ := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, iso_inner iso]
    ring
  rw [e, norm_neg]
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  rw [same_len iso, one, one_mul]
  exact ((Y * B - B * Y).le_opNorm Φ).trans (by rw [one, mul_one]; exact h)

/-- **The histories show at the start what the state shows**, for every operator `B` that leaves the question alone and that the steps `Y` change by at most `δ`. The error is at most `δ`. -/
theorem _root_.Strength.Strong.nearly [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (one : ‖Φ‖ = 1) {χ : J → V}
    (seen : ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, Word (fun i => adjoint (b i)) L s Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r) (B : V →L[ℂ] V) (δ : ℝ) (hB : ∀ a, B * q a = q a * B)
    (slow : ∀ Y, Word (fun i => adjoint (b i)) L s Y → ‖Y * B - B * Y‖ ≤ δ) : ‖∑ x : J × A, ⟪q x.2 (χ x.1), B (q x.2 (χ x.1))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ δ := by
  rw [Fintype.sum_prod_type]
  refine seen_sum' seen q (fun a => B * q a) (f := fun a u => q a u) (f' := fun a u => B (q a u)) (fun _ _ => rfl) (fun _ _ => rfl) _ _ fun Y hY => ?_
  rw [hq.shown hB]
  exact after (word_whole h.keeps hY) one (slow Y hY)

/-- `Strong.mixed` with one conclusion more: at the time zero the mixture shows what the state shows, for every operator that the steps `Y` change little. -/
theorem _root_.Strength.Strong.mixed_near [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) (hL : L ≠ 0) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T)
    (empty : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ‖r i (U t Φ) - adjoint (b i) (b i (r i (U t Φ)))‖ ≤ ε) {ρ : A → ι → ℝ} (ρ1 : ∀ a i, |ρ a i| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ)
    (sharp : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∀ Y, Word (fun i => adjoint (b i)) L s Y → ∑ a, ‖r i (q a (Y (U t Φ))) - (ρ a i : ℂ) • q a (Y (U t Φ))‖ ^ 2 ≤ σ ^ 2)
    {G ν y z : ℝ} (hG : ∑ i ∈ s, ‖v i‖ ≤ G) (hν : ν = T * (G * (ε + 2 * (L * η + κ)))) (hy : y = 2 / √L + κ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ (∀ (B : V →L[ℂ] V) (δ : ℝ), (∀ a, B * q a = q a * B) → (∀ Y, Word (fun i => adjoint (b i)) L s Y → ‖Y * B - B * Y‖ ≤ δ) → ‖∑ x, ⟪χ x, B (χ x)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ δ) ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ x, ‖adjoint (b i) (U t (χ x)) - conj (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖b i (U t (χ x)) - (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖r i (U t (χ x)) - (ρ x.2 i : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → (∀ a, B * q a = q a * B) → ‖∑ x, ⟪U t (χ x), B (U t (χ x))⟫_ℂ - ⟪U t Φ, B (U t Φ)⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      (∑ x, ‖(pull b v r s - drive v ω s (fun i => ρ x.2 i * w x.1 i) t) (U t (χ x))‖ ^ 2 ≤ (2 * G * (y + z)) ^ 2) ∧
      ∀ M : J × A → ℝ → V ≃ₗᵢ[ℂ] V, (∀ x, Evolves U₀ (M x) (drive v ω s fun i => ρ x.2 i * w x.1 i)) → ∑ x, ‖U t (χ x) - M x t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have G0 : 0 ≤ G := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hG
  have ν0 : 0 ≤ ν := by rw [hν]; positivity
  have hν' : T * ((∑ i ∈ s, ‖v i‖) * (ε + 2 * (L * η + κ))) ≤ ν := by
    rw [hν]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (by positivity)) T0
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have ey : 2 / √L + (κ + ν + ν) = y := by rw [hy]; ring
  have ez : 2 * ν + σ = z := by rw [hz]; ring
  obtain ⟨J, _, χ, ζ, ζ1, -, -, near, seen⟩ := compared (p := fun _ => (1 : V →L[ℂ] V)) (q := fun i => adjoint (b i)) (fun i => Anyclocks.single (h.short i)) (fun i j => by rw [Anyclocks.alone, Anyclocks.alone]; exact h.puts i j) hL Φ s
  simp only [Anyclocks.alone] at near seen
  simp only [one, one_pow, mul_one] at near
  have w1 : ∀ j i, ‖conj (ζ j i)‖ = 1 := fun j i => by rw [RCLike.norm_conj, ζ1]
  have cw : ∀ j i t, conj (conj (ζ j i) * turn (ω i * t)) = ζ j i * turn (-ω i * t) := fun j i t => by
    rw [map_mul, Complex.conj_conj, turn_conj, neg_mul]
  have unit : ∀ j i t, ‖conj (ζ j i) * turn (ω i * t)‖ = 1 := fun j i t => by rw [norm_mul, w1, turn_norm, one_mul]
  have hands : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∑ x : J × A, ‖adjoint (b i) (U t (q x.2 (χ x.1))) - conj (conj (ζ x.1 i) * turn (ω i * t)) • U t (q x.2 (χ x.1))‖ ^ 2 ≤ y ^ 2 := fun t t0 tT i hi => by
    have a := h.hands hq k0 n0 one e0 empty hν' T0 hL seen near hi t0 tT
    rw [ey] at a
    simpa only [cw] using a
  have fore : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∑ x : J × A, ‖b i (U t (q x.2 (χ x.1))) - (conj (ζ x.1 i) * turn (ω i * t)) • U t (q x.2 (χ x.1))‖ ^ 2 ≤ y ^ 2 := fun t t0 tT i hi =>
    (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (forth (h.full i) (h.small i) _ (unit x.1 i t)) 2).trans (hands t t0 tT i hi)
  have strong : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∑ x : J × A, ‖r i (U t (q x.2 (χ x.1))) - (ρ x.2 i : ℂ) • U t (q x.2 (χ x.1))‖ ^ 2 ≤ z ^ 2 := fun t t0 tT i hi => by
    have a := h.strengths hq k0 n0 one e0 empty hν' T0 ρ1 s0 sharp seen hi t0 tT
    rwa [ez] at a
  have force : ∀ t, 0 ≤ t → t ≤ T → ∑ x : J × A, ‖(pull b v r s - drive v ω s (fun i => ρ x.2 i * conj (ζ x.1 i)) t) (U t (q x.2 (χ x.1)))‖ ^ 2 ≤ (2 * G * (y + z)) ^ 2 := fun t t0 tT =>
    (h.forced (fun x : J × A => U t (q x.2 (χ x.1))) (fun x => ρ x.2) (fun x => ρ1 x.2) (fun x i => conj (ζ x.1 i)) (fun x => w1 x.1) t y0 z0 (hands t t0 tT) (fore t t0 tT) (strong t t0 tT)).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG zero_le_two) (add_nonneg y0 z0)) 2)
  have tot : ∑ x : J × A, ‖q x.2 (χ x.1)‖ ^ 2 = 1 := by
    have a := seen 1 1 1 0 fun Y hY => by
      rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, same_len (word_whole h.keeps hY), one]
      simp
    have e : ∑ j, ⟪(1 : V →L[ℂ] V) (χ j), (1 : V →L[ℂ] V) (χ j)⟫_ℂ = ((∑ j, ‖χ j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]
      rfl
    rw [e] at a
    have tot : ∑ j, ‖χ j‖ ^ 2 = 1 := by exact_mod_cast sub_eq_zero.mp (norm_le_zero_iff.mp a)
    rw [Fintype.sum_prod_type]
    simp only [hq.parts]
    exact tot
  refine ⟨J, inferInstance, fun x => q x.2 (χ x.1), fun j i => conj (ζ j i), w1, tot, h.nearly hq one seen, fun t t0 tT => ⟨hands t t0 tT, fore t t0 tT, strong t t0 tT, fun B hB hBq => h.shows hq k0 n0 one e0 empty hν' T0 seen t0 tT hB hBq, force t t0 tT, fun M hM => ?_⟩⟩
  have d := drift (C := 1) (r := 0) h.whole hM (fun t x => by rw [zero_mul]; simp [turn]) (fun x : J × A => q x.2 (χ x.1)) (k := 2 * G * (y + z)) (by positivity) t0 fun t' a c => by
    simp only [one_mul, mul_one]
    exact force t' a (c.trans tT)
  simpa [turn] using d

/-- `Strong.unchanging` with the same conclusion more. -/
theorem _root_.Strength.Strong.unchanging_near [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (hL : L ≠ 0) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T)
    (empty : ∀ i ∈ s, ‖r i Φ - adjoint (b i) (b i (r i Φ))‖ ≤ ε) {ρ : A → ι → ℝ} (ρ1 : ∀ a i, |ρ a i| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ)
    (sharp : ∀ i ∈ s, ∀ Y, Word (fun i => adjoint (b i)) L s Y → ∑ a, ‖r i (q a (Y Φ)) - (ρ a i : ℂ) • q a (Y Φ)‖ ^ 2 ≤ σ ^ 2)
    {G ν y z : ℝ} (hG : ∑ i ∈ s, ‖v i‖ ≤ G) (hν : ν = T * (G * (ε + 2 * (L * η + κ)))) (hy : y = 2 / √L + κ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ (∀ (B : V →L[ℂ] V) (δ : ℝ), (∀ a, B * q a = q a * B) → (∀ Y, Word (fun i => adjoint (b i)) L s Y → ‖Y * B - B * Y‖ ≤ δ) → ‖∑ x, ⟪χ x, B (χ x)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ δ) ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ x, ‖b i (U t (χ x)) - (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖r i (U t (χ x)) - (ρ x.2 i : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → (∀ a, B * q a = q a * B) → ‖∑ x, ⟪U t (χ x), B (U t (χ x))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ M : J × A → ℝ → V ≃ₗᵢ[ℂ] V, (∀ x, Evolves U₀ (M x) (drive v ω s fun i => ρ x.2 i * w x.1 i)) → ∑ x, ‖U t (χ x) - M x t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have p1 : ∀ (t : ℝ) (p : ℂ), U t Φ = p • Φ → ‖p‖ = 1 := fun t p hp => by
    have := congrArg norm hp
    rwa [LinearIsometryEquiv.norm_map, norm_smul, one, mul_one, eq_comm] at this
  obtain ⟨J, i, χ, w, w1, sum, more, all⟩ := h.mixed_near hq k0 n0 one hL e0 T0 (fun t _ _ i hi => by
    obtain ⟨p, hp⟩ := rest t
    rw [hp, map_smul, map_smul, map_smul, ← smul_sub, norm_smul, p1 t p hp, one_mul]
    exact empty i hi) ρ1 s0 (fun t _ _ i hi Y hY => by
    obtain ⟨p, hp⟩ := rest t
    have e : ∀ a, r i (q a (Y (U t Φ))) - (ρ a i : ℂ) • q a (Y (U t Φ)) = p • (r i (q a (Y Φ)) - (ρ a i : ℂ) • q a (Y Φ)) := fun a => by
      rw [hp]
      simp only [map_smul]
      module
    simp only [e, norm_smul, p1 t p hp, one_mul]
    exact sharp i hi Y hY) hG hν hy hz
  refine ⟨J, i, χ, w, w1, sum, more, fun t t0 tT => ?_⟩
  obtain ⟨-, a, c, d, -, e⟩ := all t t0 tT
  refine ⟨a, c, fun B hB hBq => ?_, e⟩
  obtain ⟨p, hp⟩ := rest t
  have e : ⟪U t Φ, B (U t Φ)⟫_ℂ = ⟪Φ, B Φ⟫_ℂ := by
    rw [hp, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, p1 t p hp]
    simp
  rw [← e]
  exact d B hB hBq

/-- `Strong.matter` with the same conclusion more. -/
theorem _root_.Strength.Strong.matter_near [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (hL : L ≠ 0) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T)
    (empty : ∀ i ∈ s, ‖r i Φ - adjoint (b i) (b i (r i Φ))‖ ≤ ε) {ρ : A → ι → ℝ} (ρ1 : ∀ a i, |ρ a i| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ) (window : ∀ a, ∀ i ∈ s, ∀ x, ‖r i (q a x) - (ρ a i : ℂ) • q a x‖ ≤ σ * ‖q a x‖)
    {G ν y z : ℝ} (hG : ∑ i ∈ s, ‖v i‖ ≤ G) (hν : ν = T * (G * (ε + 2 * (L * η + κ)))) (hy : y = 2 / √L + κ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ (∀ (B : V →L[ℂ] V) (δ : ℝ), (∀ a, B * q a = q a * B) → (∀ Y, Word (fun i => adjoint (b i)) L s Y → ‖Y * B - B * Y‖ ≤ δ) → ‖∑ x, ⟪χ x, B (χ x)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ δ) ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ x, ‖b i (U t (χ x)) - (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖r i (U t (χ x)) - (ρ x.2 i : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → (∀ a, B * q a = q a * B) → ‖∑ x, ⟪U t (χ x), B (U t (χ x))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ M : J × A → ℝ → V ≃ₗᵢ[ℂ] V, (∀ x, Evolves U₀ (M x) (drive v ω s fun i => ρ x.2 i * w x.1 i)) → ∑ x, ‖U t (χ x) - M x t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 :=
  h.unchanging_near hq k0 n0 one rest hL e0 T0 empty ρ1 s0 (fun i hi Y hY => by
    refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (window a i hi (Y Φ)) 2).trans_eq ?_
    simp only [mul_pow]
    rw [← Finset.mul_sum, hq.parts, same_len (word_whole h.keeps hY), one, one_pow, mul_one]) hG hν hy hz

end strength

#print axioms mean_near
#print axioms twice_near
#print axioms mean_twice
#print axioms slow_twice
#print axioms after
#print axioms _root_.Strength.Strong.nearly
#print axioms _root_.Strength.Strong.mixed_near
#print axioms _root_.Strength.Strong.unchanging_near
#print axioms _root_.Strength.Strong.matter_near
end Nearlykept
