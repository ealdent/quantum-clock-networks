import Shared
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- The constraint for the size s of the universe. The background has the energy
   k² s^(2q), the field has the energy H + D(s), and D falls like s^(-2/3), as
   the momenta do. -/
namespace Exact
open Filter Topology Complex Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The amplitude and its change, with the common factor g taken out. -/
noncomputable def amp (g : ℝ → ℝ) (Ψ : ℝ → E) (s : ℝ) : E := (((g s)⁻¹ : ℝ) : ℂ) • Ψ s
noncomputable def mom (g g' : ℝ → ℝ) (Ψ Ψ' : ℝ → E) (s : ℝ) : E := ((g s : ℝ) : ℂ) • Ψ' s - ((g' s : ℝ) : ℂ) • Ψ s

/-- **The constraint as two equations of first order.** -/
theorem first {g g' θ' : ℝ → ℝ} {g'' s : ℝ} {Ψ Ψ' : ℝ → E} {A : E →L[ℂ] E} (g0 : g s ≠ 0) (hg : HasDerivAt g (g' s) s) (hg' : HasDerivAt g' g'' s)
    (one : g s ^ 2 * θ' s = 1) (h1 : HasDerivAt Ψ (Ψ' s) s) (h2 : HasDerivAt Ψ' (-(((θ' s ^ 2 : ℝ) : ℂ) • Ψ s + A (Ψ s))) s) :
    HasDerivAt (amp g Ψ) ((θ' s : ℂ) • mom g g' Ψ Ψ' s) s ∧
      HasDerivAt (mom g g' Ψ Ψ') (-((θ' s : ℂ) • amp g Ψ s) - (((g s ^ 2 : ℝ) : ℂ) • A (amp g Ψ s) + ((g s * g'' : ℝ) : ℂ) • amp g Ψ s)) s := by
  have o : ((g s : ℝ) : ℂ) ^ 2 * θ' s = 1 := by exact_mod_cast one
  have g0' : ((g s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr g0
  constructor
  · convert ((hg.inv g0).ofReal_comp).smul h1 using 1
    simp only [mom]; push_cast
    have e : (g s : ℂ)⁻¹ = g s * θ' s := by field_simp; linear_combination -o
    have e2 : -(g' s : ℂ) / (g s : ℂ) ^ 2 = -(g' s * θ' s) := by field_simp; linear_combination g' s * o
    rw [Pi.inv_apply, ofReal_inv, e, e2]; module
  · convert (hg.ofReal_comp.smul h2).sub (hg'.ofReal_comp.smul h1) using 1
    simp only [amp, map_smul]; push_cast
    have e1 : (g s : ℂ) ^ 2 * (g s : ℂ)⁻¹ = g s := by field_simp
    have e2 : (g s : ℂ) * (g s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ g0'
    have e3 : (θ' s : ℂ) * (g s : ℂ)⁻¹ = g s * θ' s ^ 2 := by field_simp; linear_combination -θ' s * o
    linear_combination (norm := module) (-e3) • Ψ s + (-e1) • A (Ψ s) + (-(g'' : ℂ) * e2) • Ψ s

/-- The current. It is positive if the growing part is larger. -/
noncomputable def current (Ψ Ψ' : ℝ → E) (s : ℝ) : ℝ := -(inner ℂ (Ψ s) (Ψ' s)).im

/-- **The current stays the same** if the energies are real. -/
theorem kept {Ψ Ψ' : ℝ → E} {s : ℝ} {Ψ'' : E} (h1 : HasDerivAt Ψ (Ψ' s) s) (h2 : HasDerivAt Ψ' Ψ'' s)
    (r : (inner ℂ (Ψ s) Ψ'').im = 0) : HasDerivAt (current Ψ Ψ') 0 s := by
  have h := h1.inner ℂ h2
  have c : (inner ℂ (Ψ' s) (Ψ' s)).im = 0 := inner_self_im (𝕜 := ℂ) (Ψ' s)
  have k := (imCLM.hasFDerivAt.comp_hasDerivAt s h).neg
  convert k using 1
  rw [imCLM_apply, add_im, r, c]; norm_num

/-- It is the difference of the weights of the two turning parts. -/
theorem current_parts {g g' θ : ℝ → ℝ} {Ψ Ψ' : ℝ → E} {s : ℝ} (g0 : g s ≠ 0) :
    ‖part 1 θ (amp g Ψ) (mom g g' Ψ Ψ') s‖ ^ 2 - ‖part (-1) θ (amp g Ψ) (mom g g' Ψ Ψ') s‖ ^ 2 = current Ψ Ψ' s := by
  have pol : ∀ x p : E, ‖(1 / 2 : ℂ) • (x + (I * ((1 : ℝ) : ℂ)) • p)‖ ^ 2 - ‖(1 / 2 : ℂ) • (x + (I * ((-1 : ℝ) : ℂ)) • p)‖ ^ 2 = -(inner ℂ x p).im := fun x p => by
    have a1 := norm_add_sq (𝕜 := ℂ) x ((I * ((1 : ℝ) : ℂ)) • p)
    have a2 := norm_add_sq (𝕜 := ℂ) x ((I * ((-1 : ℝ) : ℂ)) • p)
    rw [norm_smul, norm_smul, mul_pow, mul_pow, a1, a2, inner_smul_right, inner_smul_right, norm_smul, norm_smul, norm_sign (by norm_num), norm_sign (by norm_num)]
    norm_num; ring
  simp only [part]
  rw [norm_smul (exp _), norm_smul (exp _), norm_phase, norm_phase, one_mul, one_mul, pol, current, amp, mom]
  have w : (inner ℂ (Ψ s) (Ψ s)).im = 0 := inner_self_im (𝕜 := ℂ) (Ψ s)
  rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_smul_right, conj_ofReal]
  have e : (((g s)⁻¹ : ℝ) : ℂ) * (((g s : ℝ) : ℂ) * inner ℂ (Ψ s) (Ψ' s) - ((g' s : ℝ) : ℂ) * inner ℂ (Ψ s) (Ψ s)) =
      inner ℂ (Ψ s) (Ψ' s) - (((g s)⁻¹ * g' s : ℝ) : ℂ) * inner ℂ (Ψ s) (Ψ s) := by
    have : ((g s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr g0
    push_cast; field_simp
  rw [e, sub_im, im_ofReal_mul, w, mul_zero, sub_zero]

/-! ## Powers of the size -/

theorem power (q : ℝ) {s : ℝ} (h : 0 < s) : HasDerivAt (fun s : ℝ => s ^ q) (q * s ^ (q - 1)) s := by
  have d := ((Real.hasDerivAt_log h.ne').mul_const q).exp
  have e : (fun s : ℝ => s ^ q) =ᶠ[𝓝 s] fun s => Real.exp (Real.log s * q) := by
    filter_upwards [lt_mem_nhds h] with r hr
    exact Real.rpow_def_of_pos hr q
  refine (d.congr_of_eventuallyEq e).congr_deriv ?_
  rw [Real.rpow_sub h, Real.rpow_one, Real.rpow_def_of_pos h]; field_simp

/-- Among sizes from one on, the smaller power is the smaller number. -/
theorem less {s p r : ℝ} (h : 1 ≤ s) (hp : p ≤ r) : s ^ p ≤ s ^ r := Real.rpow_le_rpow_of_exponent_le h hp

/-- **The whole field follows Schrödinger's equation if the expansion speeds
    up.** The background energy is k² s^(2q) with q > 1/3. The energy of the
    field is H + D(s), and D falls at least like s^(-2/3). Then every solution
    of the constraint is, up to an error that dies out, the sum of two states.
    One obeys Schrödinger's equation with the energy H in the time τ, the other
    one the same equation backwards. -/
theorem exact [CompleteSpace E] {H : E →L[ℂ] E} (sa : (H : E →ₗ[ℂ] E).IsSymmetric) {D : ℝ → E →L[ℂ] E} {k q d : ℝ} (k0 : 0 < k) (q0 : 1 / 3 < q)
    (hD : ∀ s, 1 ≤ s → ‖D s‖ ≤ d * s ^ (-(2 / 3) : ℝ)) (sD : ∀ s, 1 ≤ s → (D s : E →ₗ[ℂ] E).IsSymmetric) {Ψ Ψ' : ℝ → E} {τ : ℝ → ℝ}
    (hτ : ∀ s, 1 ≤ s → HasDerivAt τ (s ^ (-q) / (2 * k)) s) (h1 : ∀ s, 1 ≤ s → HasDerivAt Ψ (Ψ' s) s)
    (h2 : ∀ s, 1 ≤ s → HasDerivAt Ψ' (-((((k * s ^ q) ^ 2 : ℝ) : ℂ) • Ψ s + (H (Ψ s) + D s (Ψ s)))) s) :
    ∃ u v : E, Tendsto (fun s => ((Real.sqrt (k * s ^ q) : ℝ) : ℂ) • Ψ s -
        (exp (-(I * (k * s ^ (q + 1) / (q + 1) : ℝ))) • turn H (τ s) u + exp (I * (k * s ^ (q + 1) / (q + 1) : ℝ)) • turn H (-τ s) v)) atTop (𝓝 0) ∧
      ‖u‖ ^ 2 - ‖v‖ ^ 2 = current Ψ Ψ' 1 ∧ (u = 0 → v = 0 → ∀ᶠ s in atTop, Ψ s = 0) := by
  let θ : ℝ → ℝ := fun s => k * s ^ (q + 1) / (q + 1)
  let θ' : ℝ → ℝ := fun s => k * s ^ q
  let b : ℝ → ℝ := fun s => s ^ (-q) / k
  let b' : ℝ → ℝ := fun s => -q * s ^ (-q - 1) / k
  let r := Real.sqrt k
  let g : ℝ → ℝ := fun s => r⁻¹ * s ^ (-(q / 2))
  let g' : ℝ → ℝ := fun s => r⁻¹ * (-(q / 2) * s ^ (-(q / 2) - 1))
  let g'' : ℝ → ℝ := fun s => r⁻¹ * (-(q / 2) * ((-(q / 2) - 1) * s ^ (-(q / 2) - 1 - 1)))
  have r0 : 0 < r := Real.sqrt_pos.mpr k0
  have rr : r * r = k := Real.mul_self_sqrt k0.le
  have q1 : 0 < q := by linarith
  have pos : ∀ {s : ℝ}, 1 ≤ s → 0 < s := fun h => by linarith
  have g0 : ∀ s, 1 ≤ s → 0 < g s := fun s h => mul_pos (inv_pos.mpr r0) (Real.rpow_pos_of_pos (pos h) _)
  have gg : ∀ s, 1 ≤ s → g s ^ 2 = b s := fun s h => by
    have : s ^ (-(q / 2)) * s ^ (-(q / 2)) = s ^ (-q) := by rw [← Real.rpow_add (pos h)]; ring_nf
    simp only [g, b]; rw [← this, ← rr]; field_simp
  have one : ∀ s, 1 ≤ s → b s * θ' s = 1 := fun s h => by
    have : s ^ (-q) * s ^ q = 1 := by rw [← Real.rpow_add (pos h), neg_add_cancel, Real.rpow_zero]
    simp only [b, θ']; field_simp; linarith
  have g2 : ∀ s, 1 ≤ s → g s * g'' s = q / 2 * (q / 2 + 1) / k * s ^ (-q - 2) := fun s h => by
    have : s ^ (-(q / 2)) * s ^ (-(q / 2) - 1 - 1) = s ^ (-q - 2) := by rw [← Real.rpow_add (pos h)]; ring_nf
    simp only [g, g'']; rw [← this, ← rr]; field_simp; ring
  have dg : ∀ s, 1 ≤ s → HasDerivAt g (g' s) s := fun s h => (power _ (pos h)).const_mul _
  have dg' : ∀ s, 1 ≤ s → HasDerivAt g' (g'' s) s := fun s h => ((power _ (pos h)).const_mul _).const_mul _
  have d0 : 0 ≤ d := by
    have := (norm_nonneg _).trans (hD 1 le_rfl)
    rwa [Real.one_rpow, mul_one] at this
  -- everything that disturbs is smaller than e, and e adds up to something finite
  let δ := q - 1 / 3
  have δ0 : 0 < δ := by simp only [δ]; linarith
  let C := q / k ^ 2 + 1 / k ^ 3 + (d / k + q / 2 * (q / 2 + 1) / k)
  have c1 : 0 ≤ q / k ^ 2 := by positivity
  have c2 : 0 ≤ 1 / k ^ 3 := by positivity
  have c3 : 0 ≤ d / k := by positivity
  have c4 : 0 ≤ q / 2 * (q / 2 + 1) / k := by positivity
  have C0 : 0 ≤ C := by simp only [C]; linarith
  let e : ℝ → ℝ := fun s => C * s ^ (-δ - 1)
  let G : ℝ → ℝ := fun s => C / -δ * s ^ (-δ)
  have hG : ∀ s, 1 ≤ s → HasDerivAt G (e s) s := fun s h => by
    refine ((power (-δ) (pos h)).const_mul (C / -δ)).congr_deriv ?_
    simp only [e]; field_simp
  have top : ∀ {c p s : ℝ}, 0 ≤ c → c ≤ C → p ≤ -δ - 1 → 1 ≤ s → c * s ^ p ≤ e s := fun {c p s} hc hC hp h =>
    mul_le_mul hC (less h hp) (Real.rpow_nonneg (pos h).le _) C0
  let R : ℝ → E := fun s => ((b s : ℝ) : ℂ) • D s (amp g Ψ s) + ((g s * g'' s : ℝ) : ℂ) • amp g Ψ s
  have fst := fun s (h : 1 ≤ s) => first (A := H + D s) (θ' := θ') (g0 s h).ne' (dg s h) (dg' s h) (by rw [gg s h]; exact one s h) (h1 s h)
    (by simpa only [ContinuousLinearMap.add_apply, θ'] using h2 s h)
  obtain ⟨L, hL, zero⟩ := shared (H := H) sa (θ := θ) (θ' := θ') (b := b) (b' := b') (τ := τ) (G := G) (e := e) (X := amp g Ψ) (P := mom g g' Ψ Ψ') (R := R) (a := 1) (g := 0)
    (fun s h => by
      refine (((power (q + 1) (pos h)).const_mul k).div_const (q + 1)).congr_deriv ?_
      simp only [θ']; rw [add_sub_cancel_right]; field_simp)
    (fun s h => (power (-q) (pos h)).div_const k)
    (fun s h => (hτ s h).congr_deriv (by simp only [b]; field_simp))
    hG
    (fun s h => mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos C0 (by linarith)) (Real.rpow_nonneg (pos h).le _))
    one
    (fun s h => div_nonneg (Real.rpow_nonneg (pos h).le _) k0.le)
    (by
      have := (tendsto_rpow_neg_atTop q1).div_const k
      simpa using this)
    (fun s h => by
      have e1 : b s * b' s = -(q / k ^ 2 * s ^ (-q + (-q - 1))) := by
        rw [Real.rpow_add (pos h)]; simp only [b, b']; field_simp
      rw [e1, abs_neg, abs_of_nonneg (mul_nonneg c1 (Real.rpow_nonneg (pos h).le _))]
      exact top c1 (by simp only [C]; linarith) (by simp only [δ]; linarith) h)
    (fun s h => by
      have e1 : b s ^ 3 = 1 / k ^ 3 * s ^ (-q + (-q + -q)) := by
        rw [Real.rpow_add (pos h), Real.rpow_add (pos h)]; simp only [b]; field_simp
      rw [e1]
      exact top c2 (by simp only [C]; linarith) (by simp only [δ]; linarith) h)
    (fun s h => (fst s h).1)
    (fun s h => by
      convert (fst s h).2 using 1
      simp only [R, ContinuousLinearMap.add_apply, gg s h]; module)
    (fun s h => by
      have x0 := norm_nonneg (amp g Ψ s)
      have b0 : 0 ≤ b s := div_nonneg (Real.rpow_nonneg (pos h).le _) k0.le
      have n1 : ‖((b s : ℝ) : ℂ) • D s (amp g Ψ s)‖ ≤ d / k * s ^ (-q + -(2 / 3) : ℝ) * ‖amp g Ψ s‖ := by
        rw [norm_smul, norm_real, Real.norm_of_nonneg b0, Real.rpow_add (pos h)]
        calc b s * ‖D s (amp g Ψ s)‖ ≤ b s * (d * s ^ (-(2 / 3) : ℝ) * ‖amp g Ψ s‖) :=
              mul_le_mul_of_nonneg_left (((D s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD s h) x0)) b0
          _ = _ := by simp only [b]; field_simp
      have n2 : ‖((g s * g'' s : ℝ) : ℂ) • amp g Ψ s‖ = q / 2 * (q / 2 + 1) / k * s ^ (-q - 2) * ‖amp g Ψ s‖ := by
        rw [norm_smul, norm_real, g2 s h, Real.norm_of_nonneg (mul_nonneg c4 (Real.rpow_nonneg (pos h).le _))]
      have m1 : d / k * s ^ (-q + -(2 / 3) : ℝ) ≤ d / k * s ^ (-δ - 1) := mul_le_mul_of_nonneg_left (less h (by simp only [δ]; linarith)) c3
      have m2 : q / 2 * (q / 2 + 1) / k * s ^ (-q - 2) ≤ q / 2 * (q / 2 + 1) / k * s ^ (-δ - 1) := mul_le_mul_of_nonneg_left (less h (by simp only [δ]; linarith)) c4
      have m3 : (d / k + q / 2 * (q / 2 + 1) / k) * s ^ (-δ - 1) ≤ e s := top (by linarith) (by simp only [C]; linarith) le_rfl h
      refine (norm_add_le _ _).trans ?_
      rw [n2]
      refine (add_le_add_right n1 _).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) x0)
  have root : ∀ s, 1 ≤ s → Real.sqrt (k * s ^ q) = (g s)⁻¹ := fun s h => by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.mpr (g0 s h))]
    have g3 := (g0 s h).ne'
    have : g s ^ 2 * (k * s ^ q) = 1 := by rw [gg s h]; exact one s h
    field_simp; linarith
  have p1 := hL 1 (by norm_num)
  have p2 := hL (-1) (by norm_num)
  refine ⟨L 1, L (-1), ?_, ?_, fun u0 v0 => ?_⟩
  · have z : Tendsto (fun s => ‖part 1 θ (amp g Ψ) (mom g g' Ψ Ψ') s - turn H (1 * τ s) (L 1)‖ +
        ‖part (-1) θ (amp g Ψ) (mom g g' Ψ Ψ') s - turn H (-1 * τ s) (L (-1))‖) atTop (𝓝 0) := by
      simpa using p1.norm.add p2.norm
    refine squeeze_zero_norm' ?_ z
    filter_upwards [eventually_ge_atTop 1] with s h
    have n1 := norm_phase (-1) (θ s)
    have n2 := norm_phase 1 (θ s)
    have w1 : exp (I * ((-1 : ℝ) : ℂ) * θ s) * exp (I * ((1 : ℝ) : ℂ) * θ s) = 1 := by rw [← exp_add]; simp
    have eq : ((Real.sqrt (k * s ^ q) : ℝ) : ℂ) • Ψ s = exp (I * ((-1 : ℝ) : ℂ) * θ s) • part 1 θ (amp g Ψ) (mom g g' Ψ Ψ') s +
        exp (I * ((1 : ℝ) : ℂ) * θ s) • part (-1) θ (amp g Ψ) (mom g g' Ψ Ψ') s := by
      rw [root s h, show ((((g s)⁻¹ : ℝ) : ℂ) • Ψ s) = amp g Ψ s from rfl, part, part, smul_smul, smul_smul (exp (I * ((1 : ℝ) : ℂ) * θ s)), w1, mul_comm (exp (I * ((1 : ℝ) : ℂ) * θ s)), w1]
      push_cast; module
    have t : ((Real.sqrt (k * s ^ q) : ℝ) : ℂ) • Ψ s -
        (exp (-(I * (k * s ^ (q + 1) / (q + 1) : ℝ))) • turn H (τ s) (L 1) + exp (I * (k * s ^ (q + 1) / (q + 1) : ℝ)) • turn H (-τ s) (L (-1))) =
        exp (I * ((-1 : ℝ) : ℂ) * θ s) • (part 1 θ (amp g Ψ) (mom g g' Ψ Ψ') s - turn H (1 * τ s) (L 1)) +
          exp (I * ((1 : ℝ) : ℂ) * θ s) • (part (-1) θ (amp g Ψ) (mom g g' Ψ Ψ') s - turn H (-1 * τ s) (L (-1))) := by
      rw [eq, one_mul, neg_one_mul]
      have a1 : -(I * ((k * s ^ (q + 1) / (q + 1) : ℝ) : ℂ)) = I * ((-1 : ℝ) : ℂ) * θ s := by simp only [θ]; push_cast; ring
      have a2 : I * ((k * s ^ (q + 1) / (q + 1) : ℝ) : ℂ) = I * ((1 : ℝ) : ℂ) * θ s := by simp only [θ]; push_cast; ring
      rw [a1, a2]; module
    rw [t]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [norm_smul, n1, n2, one_mul]
  · -- the current
    have im0 : ∀ s, 1 ≤ s → (inner ℂ (Ψ s) (-((((k * s ^ q) ^ 2 : ℝ) : ℂ) • Ψ s + (H (Ψ s) + D s (Ψ s))))).im = 0 := fun s h => by
      have s1 : (inner ℂ (Ψ s) (Ψ s)).im = 0 := inner_self_im (𝕜 := ℂ) (Ψ s)
      have s2 : (inner ℂ (Ψ s) (H (Ψ s))).im = 0 := sa.im_inner_self_apply (Ψ s)
      have s3 : (inner ℂ (Ψ s) (D s (Ψ s))).im = 0 := (sD s h).im_inner_self_apply (Ψ s)
      rw [inner_neg_right, inner_add_right, inner_add_right, inner_smul_right, neg_im, add_im, add_im, im_ofReal_mul, s1, s2, s3]; norm_num
    have dc : ∀ s, 1 ≤ s → HasDerivAt (current Ψ Ψ') 0 s := fun s h => kept (h1 s h) (h2 s h) (im0 s h)
    have con : ∀ s, 1 ≤ s → current Ψ Ψ' s = current Ψ Ψ' 1 := fun s h =>
      constant_of_has_deriv_right_zero (a := 1) (b := s) (fun x hx => (dc x hx.1).continuousAt.continuousWithinAt) (fun x hx => (dc x hx.1).hasDerivWithinAt) s ⟨h, le_rfl⟩
    have lim : ∀ {ε : ℝ}, Tendsto (fun s => part ε θ (amp g Ψ) (mom g g' Ψ Ψ') s - turn H (ε * τ s) (L ε)) atTop (𝓝 0) →
        Tendsto (fun s => ‖part ε θ (amp g Ψ) (mom g g' Ψ Ψ') s‖) atTop (𝓝 ‖L ε‖) := fun {ε} h => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h)
      rw [Real.norm_eq_abs]
      have := abs_norm_sub_norm_le (part ε θ (amp g Ψ) (mom g g' Ψ Ψ') s) (turn H (ε * τ s) (L ε))
      rwa [norm_turn sa] at this
    have l := ((lim p1).pow 2).sub ((lim p2).pow 2)
    refine tendsto_nhds_unique (l.congr' ?_) tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with s h
    rw [current_parts (g0 s h).ne', con s h]
  · filter_upwards [zero u0 v0, eventually_ge_atTop 1] with s hs h
    have : amp g Ψ s = 0 := hs.1
    rw [amp, smul_eq_zero] at this
    exact this.resolve_left (ofReal_ne_zero.mpr (inv_ne_zero (g0 s h).ne'))

#print axioms first
#print axioms kept
#print axioms current_parts
#print axioms power
#print axioms exact
end Exact
