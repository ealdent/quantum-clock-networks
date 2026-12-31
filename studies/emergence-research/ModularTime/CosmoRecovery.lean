import ModularTime.CosmoClock

noncomputable section
namespace ModularTime.Cosmo
open Real
open scoped InnerProductSpace

/-!
# Exact geometric recovery from one or two raw quantum wave modes

1. **Single massless mode (`Ω_k = k²`):** From `β_k(u) = -k² v(u)²` and
   `α(u) = n(u) - μ(u)` on a `C³` clock chart, one mode recovers `|v(u)|`,
   the chart acceleration `n(u) = β̇_k / (2 β_k)`, and the signed inertia rate
   `μ(u) = β̇_k / (2 β_k) - α(u)` (completely independent of `k` and gain `g_k`).
   - In 3+1D flat FLRW (`M = a²`), this gives the exact signed cosmic expansion
     rate `ȧ/a = β̇_k / (4 β_k) - α/2` (tracking expansion, contraction, and
     bounces `ȧ = 0` smoothly).
   - In polarized `T³` Gowdy (`M = t`, `η = t`), this gives the exact absolute
     area `t(u)` and signed rate `dt/du`.

2. **Two modes with unknown mass/curvature potential (`Ω_k = k² + V(η)`):**
   Two distinct wavenumbers `k ≠ l` cancel `V(η)` to recover `|v(u)|`, signed
   `μ(u)`, and the unknown potential `V(η(u))`.

3. **Increment-only observations (`D_k(x, y) = ‖F_k(x) - F_k(y)‖²`):**
   Even when absolute field offsets are unknown, `Y_k = Ḟ_k` satisfies a closed
   2nd-order ODE whose 2×2 Gram matrix retains a strict Heisenberg uncertainty
   floor `det H₂ ≥ k⁴ v⁴ (Im ⟪F, Ḟ⟫)²`, and two harmonics recover `|v(u)|`,
   `n(u)`, and signed `μ(u)`.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Derivative of `β_k(x) = -k² v(x)²`. -/
theorem beta_deriv {v : ℝ → ℝ} {u dv k : ℝ} (hv : HasDerivAt v dv u) :
    HasDerivAt (fun x => -(k^2 * (v x)^2)) (-(2 * k^2 * v u * dv)) u := by
  convert ((hv.pow 2).const_mul (k^2)).neg using 1
  ring

/-- Single-mode recovery of the conformal lapse magnitude `|v(u)|`. -/
theorem single_lapse {k v : ℝ} (hk : 0 < k) :
    √(-(-(k^2 * v^2))) / k = |v| := by
  rw [neg_neg, ← mul_pow, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hk,
    mul_div_cancel_left₀ _ hk.ne']

/-- Single-mode recovery of the chart acceleration `n = v̇/v`, independent of
`k` (for any `k ≠ 0` and `v ≠ 0`). -/
theorem single_accel {k v dv : ℝ} (hk : k ≠ 0) (hv : v ≠ 0) :
    (-(2 * k^2 * v * dv)) / (2 * (-(k^2 * v^2))) = dv / v := by
  field_simp

/-- Single-mode recovery of the signed inertia rate `μ = Ṁ/M` (independent of
`k` and detector gain). -/
theorem single_inertia_rate {k v dv μ : ℝ} (hk : k ≠ 0) (hv : v ≠ 0) :
    (-(2 * k^2 * v * dv)) / (2 * (-(k^2 * v^2))) - (dv / v - μ) = μ := by
  rw [single_accel hk hv]
  ring

/-- In 3+1D flat FLRW (`M = a²`, so `μ = 2 ȧ/a`), one mode recovers the exact
signed cosmic expansion rate `ȧ/a`, valid through expansion (`> 0`),
contraction (`< 0`), and nonsingular bounces (`= 0`). -/
theorem flrw_expansion_rate {k v dv a da : ℝ}
    (hk : k ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0) :
    (-(2 * k^2 * v * dv)) / (4 * (-(k^2 * v^2))) - (dv / v - 2 * (da / a)) / 2 =
      da / a := by
  field_simp
  ring

/-- Specialized to polarized `T³` Gowdy (`M(t) = t`, `η = t`, `μ = v / t`),
one mode on a `C³` dial recovers both the exact positive area `t` and the
signed rate `dt/du = v`. -/
theorem gowdy_single_mode {k t v dv : ℝ}
    (hk : 0 < k) (ht : 0 < t) (hv : v ≠ 0) :
    let β := -(k^2 * v^2)
    let dβ := -(2 * k^2 * v * dv)
    let α := dv / v - v / t
    let r := dβ / (2 * β) - α
    √(-β) / (k * |r|) = t ∧ (√(-β) / (k * |r|)) * r = v := by
  intro β dβ α r
  have hr : r = v / t := by
    dsimp only [r, dβ, β, α]
    exact single_inertia_rate hk.ne' hv
  have h1 : √(-β) / (k * |r|) = t := by
    rw [hr, abs_div, abs_of_pos ht, ← div_div, single_lapse hk]
    have hvabs : |v| ≠ 0 := abs_ne_zero.mpr hv
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1, hr]
  field_simp

/-- Two-mode recovery with an arbitrary unknown mass or curvature potential
`V(η)` (`β_k = -v² (k² + V)`, `β_l = -v² (l² + V)`, `k ≠ l`, `k, l > 0`):
recovers `|v|`, `n = v̇/v`, signed `μ`, and `V` itself. -/
theorem two_mode_potential {k l v dv μ V dV : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k ≠ l) (hv : v ≠ 0) :
    let βk := -(v^2 * (k^2 + V))
    let βl := -(v^2 * (l^2 + V))
    let dβk := -(2 * v * dv * (k^2 + V) + v^2 * dV)
    let dβl := -(2 * v * dv * (l^2 + V) + v^2 * dV)
    let α := dv / v - μ
    √(-(βk - βl) / (k^2 - l^2)) = |v| ∧
    (dβk - dβl) / (2 * (βk - βl)) - α = μ ∧
    (βl * k^2 - βk * l^2) / (βk - βl) = V := by
  intro βk βl dβk dβl α
  have hsq : k^2 - l^2 ≠ 0 := by
    intro h
    have : (k - l) * (k + l) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hkl (sub_eq_zero.mp h1)
    · linarith
  have hdiff : βk - βl = -(v^2 * (k^2 - l^2)) := by
    dsimp only [βk, βl]; ring
  have hddiff : dβk - dβl = -(2 * v * dv * (k^2 - l^2)) := by
    dsimp only [dβk, dβl]; ring
  have hden : βk - βl ≠ 0 := by
    rw [hdiff]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hv) hsq)
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiff, neg_neg, mul_div_cancel_right₀ _ hsq, Real.sqrt_sq_eq_abs]
  · rw [hddiff, hdiff]
    dsimp only [α]
    field_simp
    ring
  · have hnum : βl * k^2 - βk * l^2 = -(v^2 * (k^2 - l^2)) * V := by
      dsimp only [βk, βl]; ring
    rw [hnum, hdiff, mul_div_cancel_left₀ _ (by rw [← hdiff]; exact hden)]

/-- Increment-only second-order ODE: if `F` satisfies `F'' = α F' + β F` with
`β ≠ 0` and `β' = 2 n β` (as holds for `β = -k² v²`), then the velocity
trajectory `Y = F'` satisfies the closed 2nd-order ODE
`Y'' = (α + 2n) Y' + (α' - 2nα + β) Y`. -/
theorem increment_ode
    {F Y Y' : ℝ → E} {α β : ℝ → ℝ} {u dα n : ℝ}
    (hF : HasDerivAt F (Y u) u) (hY : HasDerivAt Y (Y' u) u)
    (hα : HasDerivAt α dα u) (hβ : HasDerivAt β (2 * n * β u) u)
    (heq : Y' = fun x => α x • Y x + β x • F x) :
    HasDerivAt Y'
      (((α u + 2 * n) : ℝ) • Y' u + ((dα - 2 * n * α u + β u) : ℝ) • Y u) u := by
  have h1 : HasDerivAt (fun x => α x • Y x + β x • F x)
      ((α u • Y' u + dα • Y u) + (β u • Y u + (2 * n * β u) • F u)) u :=
    (hα.smul hY).add (hβ.smul hF)
  rw [← heq] at h1
  convert h1 using 1
  have hFY : β u • F u = Y' u - α u • Y u := by
    have hu : Y' u = α u • Y u + β u • F u := congrFun heq u
    rw [hu, add_sub_cancel_left]
  have h2n : (2 * n * β u) • F u = (2 * n) • (Y' u - α u • Y u) := by
    rw [← hFY, mul_smul]
  rw [h2n, smul_sub, smul_smul, add_smul, add_smul, sub_smul]
  abel

/-- Heisenberg nondegeneracy transfers to the increment pair `(Y, Y')`:
`Im ⟪Y, Y'⟫ = -β * Im ⟪F, Y⟫`, so `det H₂ ≥ β² (Im ⟪F, Y⟫)² > 0`. -/
theorem increment_heisenberg {F Y Y' : E} {α β : ℝ}
    (heq : Y' = α • Y + β • F) :
    (β * (⟪F, Y⟫_ℂ).im)^2 ≤ gramDet Y Y' := by
  have him : (⟪Y, Y'⟫_ℂ).im = -(β * (⟪F, Y⟫_ℂ).im) := by
    have hconj : (⟪Y, F⟫_ℂ).im = -(⟪F, Y⟫_ℂ).im := by
      rw [← inner_conj_symm, Complex.conj_im]
    rw [heq, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul,
      inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [Complex.add_im, Complex.im_ofReal_mul, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_im, mul_zero, zero_add, hconj]
    ring
  have hsq : ((⟪Y, Y'⟫_ℂ).im)^2 = (β * (⟪F, Y⟫_ℂ).im)^2 := by
    rw [him, neg_sq]
  rw [← hsq]
  exact det_ge_im_sq Y Y'

/-- Two-harmonic recovery from increment-only Gram coefficients
`A = α + 2n = 3n - μ` and `B_k = α' - 2nα - k² v²`: recovers `|v|`, `n`,
and signed `μ` even when absolute field offsets are unobservable. -/
theorem increment_two_mode {k l v dv μ dα ddα : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k ≠ l) (hv : v ≠ 0) :
    let n := dv / v
    let α := n - μ
    let A := α + 2 * n
    let Bk := dα - 2 * n * α - k^2 * v^2
    let Bl := dα - 2 * n * α - l^2 * v^2
    let dBk := ddα - 2 * k^2 * v * dv
    let dBl := ddα - 2 * l^2 * v * dv
    √(-(Bk - Bl) / (k^2 - l^2)) = |v| ∧
    (dBk - dBl) / (2 * (Bk - Bl)) = n ∧
    3 * ((dBk - dBl) / (2 * (Bk - Bl))) - A = μ := by
  intro n α A Bk Bl dBk dBl
  have hsq : k^2 - l^2 ≠ 0 := by
    intro h
    have : (k - l) * (k + l) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hkl (sub_eq_zero.mp h1)
    · linarith
  have hB : Bk - Bl = -(v^2 * (k^2 - l^2)) := by dsimp only [Bk, Bl]; ring
  have hdB : dBk - dBl = -(2 * v * dv * (k^2 - l^2)) := by dsimp only [dBk, dBl]; ring
  have hn : (dBk - dBl) / (2 * (Bk - Bl)) = n := by
    rw [hdB, hB]; dsimp only [n]; field_simp
  refine ⟨?_, hn, ?_⟩
  · rw [hB, neg_neg, mul_div_cancel_right₀ _ hsq, Real.sqrt_sq_eq_abs]
  · rw [hn]; dsimp only [A, α]; ring

end ModularTime.Cosmo
