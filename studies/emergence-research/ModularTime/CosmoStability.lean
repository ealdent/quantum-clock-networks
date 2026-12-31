import ModularTime.CosmoRecovery

noncomputable section
namespace ModularTime.Cosmo
open Real
open scoped InnerProductSpace

/-!
# Quantitative perturbation stability stabilized by the Heisenberg floor

Because the quantum commutator forces `Δ = gramDet x y ≥ (Im ⟪x, y⟫)² > 0`
on every quantum state (whereas a classical trajectory can have `Δ = 0`), the
2×2 Cramer inversion `(β, α)` obeys an explicit finite-noise error bound
controlled directly by the Heisenberg uncertainty floor.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Perturbation bound on the 2×2 symmetric determinant. -/
theorem det_perturb {g00 g01 g11 t00 t01 t11 M δ : ℝ}
    (h00 : |g00| ≤ M) (h01 : |g01| ≤ M) (h11 : |g11| ≤ M)
    (e00 : |t00 - g00| ≤ δ) (e01 : |t01 - g01| ≤ δ) (e11 : |t11 - g11| ≤ δ) :
    |(t00 * t11 - t01^2) - (g00 * g11 - g01^2)| ≤ (4 * M + 2 * δ) * δ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans h00
  have hδ : 0 ≤ δ := (abs_nonneg _).trans e00
  have ht00 : |t00| ≤ M + δ := by
    have := abs_sub_le t00 g00 0
    simp only [sub_zero] at this
    linarith
  have ht01 : |t01 + g01| ≤ 2 * M + δ := by
    have h1 : t01 + g01 = (t01 - g01) + 2 * g01 := by ring
    rw [h1]
    calc |t01 - g01 + 2 * g01|
        ≤ |t01 - g01| + |2 * g01| := abs_add_le _ _
      _ = |t01 - g01| + 2 * |g01| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ δ + 2 * M := by linarith
      _ = 2 * M + δ := by ring
  have hid : (t00 * t11 - t01^2) - (g00 * g11 - g01^2) =
      (t00 - g00) * g11 + t00 * (t11 - g11) - (t01 - g01) * (t01 + g01) := by ring
  rw [hid]
  calc |(t00 - g00) * g11 + t00 * (t11 - g11) - (t01 - g01) * (t01 + g01)|
      ≤ |(t00 - g00) * g11 + t00 * (t11 - g11)| + |(t01 - g01) * (t01 + g01)| := abs_sub _ _
    _ ≤ |(t00 - g00) * g11| + |t00 * (t11 - g11)| + |(t01 - g01) * (t01 + g01)| := by
        linarith [abs_add_le ((t00 - g00) * g11) (t00 * (t11 - g11))]
    _ = |t00 - g00| * |g11| + |t00| * |t11 - g11| + |t01 - g01| * |t01 + g01| := by
        simp only [abs_mul]
    _ ≤ δ * M + (M + δ) * δ + δ * (2 * M + δ) := by
        gcongr
    _ = (4 * M + 2 * δ) * δ := by ring

/-- Explicit Cramer perturbation bound for noisy 2×2 Gram measurements. -/
theorem cramer_stability
    {g00 g01 g11 g02 g12 t00 t01 t11 t02 t12 α β M δ : ℝ}
    (heq0 : g02 = α * g01 + β * g00) (heq1 : g12 = α * g11 + β * g01)
    (h00 : |g00| ≤ M) (h01 : |g01| ≤ M) (h11 : |g11| ≤ M)
    (e00 : |t00 - g00| ≤ δ) (e01 : |t01 - g01| ≤ δ) (e11 : |t11 - g11| ≤ δ)
    (e02 : |t02 - g02| ≤ δ) (e12 : |t12 - g12| ≤ δ)
    (hmargin : (4 * M + 2 * δ) * δ < g00 * g11 - g01^2) :
    let Δ := g00 * g11 - g01^2
    let gap := Δ - (4 * M + 2 * δ) * δ
    |cramerBeta t00 t01 t11 t02 t12 - β| ≤
      2 * (M + δ) * (1 + |α| + |β|) * δ / gap ∧
    |cramerAlpha t00 t01 t11 t02 t12 - α| ≤
      2 * (M + δ) * (1 + |α| + |β|) * δ / gap := by
  intro Δ gap
  have hM : 0 ≤ M := (abs_nonneg _).trans h00
  have hδ : 0 ≤ δ := (abs_nonneg _).trans e00
  have hgap : 0 < gap := sub_pos.mpr hmargin
  have hdp := det_perturb h00 h01 h11 e00 e01 e11
  set Δt := t00 * t11 - t01^2
  have hΔt_ge : gap ≤ Δt := by
    have := (abs_le.mp hdp).1
    dsimp only [gap, Δ, Δt] at *
    linarith
  have hΔt_pos : 0 < Δt := hgap.trans_le hΔt_ge
  have ht00 : |t00| ≤ M + δ := by
    have := abs_sub_le t00 g00 0; simp only [sub_zero] at this; linarith
  have ht01 : |t01| ≤ M + δ := by
    have := abs_sub_le t01 g01 0; simp only [sub_zero] at this; linarith
  have ht11 : |t11| ≤ M + δ := by
    have := abs_sub_le t11 g11 0; simp only [sub_zero] at this; linarith
  set r0 := (t02 - g02) - (t00 - g00) * β - (t01 - g01) * α
  set r1 := (t12 - g12) - (t01 - g01) * β - (t11 - g11) * α
  have hr0 : |r0| ≤ (1 + |α| + |β|) * δ := by
    dsimp only [r0]
    calc |(t02 - g02) - (t00 - g00) * β - (t01 - g01) * α|
        ≤ |(t02 - g02) - (t00 - g00) * β| + |(t01 - g01) * α| := abs_sub _ _
      _ ≤ |t02 - g02| + |(t00 - g00) * β| + |(t01 - g01) * α| := by
          linarith [abs_sub (t02 - g02) ((t00 - g00) * β)]
      _ = |t02 - g02| + |t00 - g00| * |β| + |t01 - g01| * |α| := by simp only [abs_mul]
      _ ≤ δ + δ * |β| + δ * |α| := by gcongr
      _ = (1 + |α| + |β|) * δ := by ring
  have hr1 : |r1| ≤ (1 + |α| + |β|) * δ := by
    dsimp only [r1]
    calc |(t12 - g12) - (t01 - g01) * β - (t11 - g11) * α|
        ≤ |(t12 - g12) - (t01 - g01) * β| + |(t11 - g11) * α| := abs_sub _ _
      _ ≤ |t12 - g12| + |(t01 - g01) * β| + |(t11 - g11) * α| := by
          linarith [abs_sub (t12 - g12) ((t01 - g01) * β)]
      _ = |t12 - g12| + |t01 - g01| * |β| + |t11 - g11| * |α| := by simp only [abs_mul]
      _ ≤ δ + δ * |β| + δ * |α| := by gcongr
      _ = (1 + |α| + |β|) * δ := by ring
  constructor
  · have hdiff : cramerBeta t00 t01 t11 t02 t12 - β = (t11 * r0 - t01 * r1) / Δt := by
      unfold cramerBeta
      have hne : t00 * t11 - t01^2 ≠ 0 := hΔt_pos.ne'
      rw [div_sub' hne]
      dsimp only [Δt, r0, r1]
      rw [heq0, heq1]
      congr 1; ring
    rw [hdiff, abs_div, abs_of_pos hΔt_pos]
    have hnum : |t11 * r0 - t01 * r1| ≤ 2 * (M + δ) * (1 + |α| + |β|) * δ := by
      calc |t11 * r0 - t01 * r1|
          ≤ |t11 * r0| + |t01 * r1| := abs_sub _ _
        _ = |t11| * |r0| + |t01| * |r1| := by simp only [abs_mul]
        _ ≤ (M + δ) * ((1 + |α| + |β|) * δ) + (M + δ) * ((1 + |α| + |β|) * δ) := by gcongr
        _ = 2 * (M + δ) * (1 + |α| + |β|) * δ := by ring
    exact div_le_div₀ (by positivity) hnum hgap hΔt_ge
  · have hdiff : cramerAlpha t00 t01 t11 t02 t12 - α = (t00 * r1 - t01 * r0) / Δt := by
      unfold cramerAlpha
      have hne : t00 * t11 - t01^2 ≠ 0 := hΔt_pos.ne'
      rw [div_sub' hne]
      dsimp only [Δt, r0, r1]
      rw [heq0, heq1]
      congr 1; ring
    rw [hdiff, abs_div, abs_of_pos hΔt_pos]
    have hnum : |t00 * r1 - t01 * r0| ≤ 2 * (M + δ) * (1 + |α| + |β|) * δ := by
      calc |t00 * r1 - t01 * r0|
          ≤ |t00 * r1| + |t01 * r0| := abs_sub _ _
        _ = |t00| * |r1| + |t01| * |r0| := by simp only [abs_mul]
        _ ≤ (M + δ) * ((1 + |α| + |β|) * δ) + (M + δ) * ((1 + |α| + |β|) * δ) := by gcongr
        _ = 2 * (M + δ) * (1 + |α| + |β|) * δ := by ring
    exact div_le_div₀ (by positivity) hnum hgap hΔt_ge

/-- Direct lapse-magnitude stability from a perturbed `β̃ ≤ 0` near `β < 0`. -/
theorem lapse_stability {k β βt : ℝ} (hk : 0 < k) (hβ : β < 0) (hβt : βt ≤ 0) :
    |√(-βt) / k - √(-β) / k| ≤ |βt - β| / (k * √(-β)) := by
  have hp : 0 < -β := neg_pos.mpr hβ
  have hpt : 0 ≤ -βt := neg_nonneg.mpr hβt
  have hsq : 0 < √(-β) := Real.sqrt_pos.mpr hp
  have hsum : √(-β) ≤ √(-βt) + √(-β) := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hpos : 0 < √(-βt) + √(-β) := hsq.trans_le hsum
  have hid : (√(-βt) - √(-β)) * (√(-βt) + √(-β)) = -(βt - β) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hpt, Real.sq_sqrt hp.le]
    ring
  have hroot : |√(-βt) - √(-β)| = |βt - β| / (√(-βt) + √(-β)) := by
    have h1 : |√(-βt) - √(-β)| * (√(-βt) + √(-β)) = |βt - β| := by
      rw [← abs_of_pos hpos, ← abs_mul, hid, abs_neg]
    exact (eq_div_iff hpos.ne').mpr h1
  rw [← sub_div, abs_div, abs_of_pos hk, hroot, div_div, mul_comm (√(-βt) + √(-β)) k]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by gcongr)

/-- Expansion-rate stability for flat 3+1D FLRW (`ȧ/a = β̇/(4β) - α/2`):
bounding `ȧ/a` requires an explicit derivative-error bound `|dβ̃ - dβ|` in
addition to pointwise bounds on `|β̃ - β|` and `|α̃ - α|`. -/
theorem expansion_rate_stability {α αt β βt dβ dβt : ℝ}
    (hβ : β < 0) (hβt : βt < 0) :
    |(dβt / (4 * βt) - αt / 2) - (dβ / (4 * β) - α / 2)| ≤
      |dβt - dβ| / (4 * |βt|) + |dβ| * |βt - β| / (4 * |βt| * |β|) + |αt - α| / 2 := by
  have hβne : β ≠ 0 := hβ.ne
  have hβtne : βt ≠ 0 := hβt.ne
  have hsplit : (dβt / (4 * βt) - αt / 2) - (dβ / (4 * β) - α / 2) =
      (dβt - dβ) / (4 * βt) - dβ * (βt - β) / (4 * βt * β) - (αt - α) / 2 := by
    field_simp [hβne, hβtne]; ring
  rw [hsplit]
  have h1 : |(dβt - dβ) / (4 * βt)| = |dβt - dβ| / (4 * |βt|) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h2 : |dβ * (βt - β) / (4 * βt * β)| = |dβ| * |βt - β| / (4 * |βt| * |β|) := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h3 : |(αt - α) / 2| = |αt - α| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |(dβt - dβ) / (4 * βt) - dβ * (βt - β) / (4 * βt * β) - (αt - α) / 2|
      ≤ |(dβt - dβ) / (4 * βt) - dβ * (βt - β) / (4 * βt * β)| + |(αt - α) / 2| := abs_sub _ _
    _ ≤ |(dβt - dβ) / (4 * βt)| + |dβ * (βt - β) / (4 * βt * β)| + |(αt - α) / 2| := by
        linarith [abs_sub ((dβt - dβ) / (4 * βt)) (dβ * (βt - β) / (4 * βt * β))]
    _ = |dβt - dβ| / (4 * |βt|) + |dβ| * |βt - β| / (4 * |βt| * |β|) + |αt - α| / 2 := by
        rw [h1, h2, h3]

end ModularTime.Cosmo
