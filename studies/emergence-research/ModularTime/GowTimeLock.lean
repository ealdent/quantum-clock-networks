import ModularTime.GowBudget
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter Complex
open scoped Topology
set_option maxHeartbeats 1200000

/-!
# Exact dynamical ceiling (`p = 5`) and time-locking of instantaneous Gowdy domains

For the instantaneous-oscillator regularity domains
`D_p(z) = { w : Waves | budget p (fun n => (w n).excess z) }`:
1. `Waves.conserved_subfive`: for every real `p < 5`, `D_p(s) = D_p(t)` for all
   positive `s, t` (two-way dynamical propagation).
2. `Moments.anisotropy_lower`: via the exact complex moment ODE
   `Z' + (2 i r / h) Z = (r' / r) E` for `Z = (r P - Q/r) + 2 i R`, every
   state satisfies `e(s) + e(t) ≥ c(s,t) h⁶` for sufficiently small `h` whenever
   `s ≠ t`.
3. `Waves.disjoint_five`: for every `p ≥ 5` and every `s ≠ t`,
   `D_p(s) ∩ D_p(t) = ∅`. No quantum history can be `k⁵`-regular with respect to
   the instantaneous oscillator at two distinct cosmic areas.
-/

variable {s t h : ℝ}

/-- Two-way dynamical propagation of `budget p` holds throughout the entire
sub-quintic range `p < 5`. -/
theorem Waves.move_subfive {w : Waves} {p : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hp : p < 5)
    (hreg : budget p (fun n => (w n).excess s)) :
    budget p (fun n => (w n).excess t) := by
  have hsix : budget p (fun n => (tick n)^6) :=
    budget.power (a := 6) (C := 1) (by norm_num; linarith) (fun n => by
      rw [one_mul, abs_of_pos (pow_pos (tick_pos n) 6)])
  have ha := (small_tick.pow 3).const_mul (cost s t)
  norm_num at ha
  unfold budget at hreg hsix ⊢
  apply Summable.of_norm_bounded_eventually_nat
    ((hreg.mul_left 2).add (hsix.mul_left (2 * (cost s t)^2)))
  filter_upwards [ha.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hv := (w n).transport hs ht (le_of_lt hn)
  have htpos := tick_pos n
  have hrpos : 0 < (tick n) ^ (-p) := Real.rpow_pos_of_pos htpos _
  have henn := (w n).nonnegative ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrpos.le henn)]
  calc (tick n) ^ (-p) * (w n).excess t
      ≤ (tick n) ^ (-p) * (2 * (w n).excess s + 2 * (cost s t)^2 * (tick n)^6) :=
        mul_le_mul_of_nonneg_left hv hrpos.le
    _ = 2 * ((tick n) ^ (-p) * (w n).excess s) +
        2 * (cost s t)^2 * ((tick n) ^ (-p) * (tick n)^6) := by ring

/-- Exact domain invariance `D_p(s) = D_p(t)` for all `p < 5`. -/
theorem Waves.conserved_subfive (w : Waves) {p : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hp : p < 5) :
    budget p (fun n => (w n).excess s) ↔ budget p (fun n => (w n).excess t) :=
  ⟨Waves.move_subfive hs ht hp, Waves.move_subfive ht hs hp⟩

namespace Moments
variable (m : Moments h)

/-- Complex instantaneous anisotropy `Z = (r P - Q/r) + 2 i R`. -/
def aniso (z : ℝ) : ℂ :=
  ((rate h z * m.P z - m.Q z / rate h z : ℝ) : ℂ) + ((2 * m.R z : ℝ) : ℂ) * I

/-- Exact norm bound `‖Z(z)‖² ≤ e(z)² + 4 e(z)` from Heisenberg uncertainty. -/
theorem aniso_norm_sq {z : ℝ} (hz : 0 < z) :
    ‖m.aniso z‖^2 ≤ (m.excess z)^2 + 4 * m.excess z := by
  have hr := rate_pos h z
  have hheis := m.heis z hz
  have hsq : ‖m.aniso z‖^2 = (rate h z * m.P z - m.Q z / rate h z)^2 + (2 * m.R z)^2 := by
    rw [← Complex.normSq_eq_norm_sq, aniso, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      mul_one, zero_add, add_zero]
    ring
  rw [hsq]
  have hprod : rate h z * m.P z * (m.Q z / rate h z) = m.P z * m.Q z := by field_simp
  unfold excess load
  nlinarith only [hheis, hprod]

/-- Exact complex moment ODE `Z'(z) = -(2 i r / h) Z(z) - (h² / (4 z³ r²)) E(z)`. -/
theorem aniso_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt m.aniso
      ((-(2 * rate h z / h : ℝ) : ℂ) * I * m.aniso z -
        ((h^2 / (4 * z^3 * (rate h z)^2) * m.load z : ℝ) : ℂ)) z := by
  have hr := rate_pos h z
  have hh := m.hp
  have hA : HasDerivAt (fun w => rate h w * m.P w - m.Q w / rate h w)
      (-(h^2 / (4 * z^3 * (rate h z)^2) * m.load z) + 4 * rate h z / h * m.R z) z := by
    convert ((rate_deriv h hz).mul (m.dp z hz)).sub
      ((m.dq z hz).div (rate_deriv h hz) hr.ne') using 1
    rw [← rate_sq, load]
    field_simp
    ring
  have hB : HasDerivAt (fun w => 2 * m.R w)
      (-(2 * rate h z / h) * (rate h z * m.P z - m.Q z / rate h z)) z := by
    convert (m.dr z hz).const_mul 2 using 1
    rw [← rate_sq]
    field_simp
    ring
  have hAc : HasDerivAt (fun w => ((rate h w * m.P w - m.Q w / rate h w : ℝ) : ℂ))
      ((-(h^2 / (4 * z^3 * (rate h z)^2) * m.load z) + 4 * rate h z / h * m.R z : ℝ) : ℂ) z :=
    hA.ofReal_comp
  have hBc : HasDerivAt (fun w => ((2 * m.R w : ℝ) : ℂ) * I)
      (((-(2 * rate h z / h) * (rate h z * m.P z - m.Q z / rate h z) : ℝ) : ℂ) * I) z :=
    hB.ofReal_comp.mul_const I
  convert hAc.add hBc using 1
  unfold aniso
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

/-- Monomial integrating-by-parts primitive
`G₀(z) = exp(2 i z / h) * (Z(z) - i h³/(4 z³) - 3 h⁴/(8 z⁴))`. -/
def shifted (z : ℝ) : ℂ :=
  Complex.exp (((2 * z / h : ℝ) : ℂ) * I) *
    (m.aniso z - ((h^3 / (4 * z^3) : ℝ) : ℂ) * I - ((3 * h^4 / (8 * z^4) : ℝ) : ℂ))

/-- Exact derivative of `shifted`, in which both the `O(h²)` and `O(h³)`
oscillatory forcing terms cancel identically. -/
theorem shifted_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt m.shifted
      (Complex.exp (((2 * z / h : ℝ) : ℂ) * I) *
        (-(((2 * (rate h z - 1) / h : ℝ) : ℂ) * I) * m.aniso z
          - ((h^2 / (4 * z^3 * (rate h z)^2) * m.excess z : ℝ) : ℂ)
          + (((h^4 / (8 * z^5 * (rate h z)^2) + 3 * h^4 / (2 * z^5) : ℝ) : ℂ)))) z := by
  have hh := m.hp
  have hr := rate_pos h z
  have hphase : HasDerivAt (fun w => Complex.exp (((2 * w / h : ℝ) : ℂ) * I))
      (Complex.exp (((2 * z / h : ℝ) : ℂ) * I) * (((2 / h : ℝ) : ℂ) * I)) z := by
    have hd : HasDerivAt (fun w : ℝ => ((2 * w / h : ℝ) : ℂ) * I)
        (((2 / h : ℝ) : ℂ) * I) z := by
      have h1 : HasDerivAt (fun w : ℝ => 2 * w / h) (2 / h) z := by
        convert ((hasDerivAt_id' z).const_mul 2).div_const h using 1
        ring
      exact h1.ofReal_comp.mul_const I
    exact hd.cexp
  have hsig : HasDerivAt (fun w : ℝ => h^3 / (4 * w^3)) (-(3 * h^3 / (4 * z^4))) z := by
    have hden : 4 * z^3 ≠ 0 := by positivity
    convert (hasDerivAt_const z (h^3)).div (((hasDerivAt_id' z).fun_pow 3).const_mul 4) hden using 1
    norm_num
    field_simp
  have hsig2 : HasDerivAt (fun w : ℝ => 3 * h^4 / (8 * w^4)) (-(3 * h^4 / (2 * z^5))) z := by
    have hden : 8 * z^4 ≠ 0 := by positivity
    convert (hasDerivAt_const z (3 * h^4)).div (((hasDerivAt_id' z).fun_pow 4).const_mul 8) hden using 1
    norm_num
    field_simp
    ring
  have hinner : HasDerivAt
      (fun w => m.aniso w - ((h^3 / (4 * w^3) : ℝ) : ℂ) * I - ((3 * h^4 / (8 * w^4) : ℝ) : ℂ))
      ((-(2 * rate h z / h : ℝ) : ℂ) * I * m.aniso z -
        ((h^2 / (4 * z^3 * (rate h z)^2) * m.load z : ℝ) : ℂ) -
        ((-(3 * h^3 / (4 * z^4) : ℝ) : ℂ) * I) -
        ((-(3 * h^4 / (2 * z^5) : ℝ) : ℂ))) z := by
    simpa only [Complex.ofReal_neg] using
      ((m.aniso_deriv hz).fun_sub (hsig.ofReal_comp.mul_const I)).fun_sub hsig2.ofReal_comp
  convert hphase.mul hinner using 1
  have h4 : 4 * z^2 * ((rate h z)^2 - 1) = h^2 := by
    rw [rate_sq, q]; field_simp; ring
  have hload : m.load z = 2 + m.excess z := by unfold excess; ring
  rw [hload]
  have hkey : ((2 / h : ℝ) : ℂ) * I *
      (m.aniso z - ((h^3 / (4 * z^3) : ℝ) : ℂ) * I - ((3 * h^4 / (8 * z^4) : ℝ) : ℂ)) +
      ((-(2 * rate h z / h : ℝ) : ℂ) * I * m.aniso z -
        ((h^2 / (4 * z^3 * (rate h z)^2) * (2 + m.excess z) : ℝ) : ℂ) -
        ((-(3 * h^3 / (4 * z^4) : ℝ) : ℂ) * I) -
        ((-(3 * h^4 / (2 * z^5) : ℝ) : ℂ))) =
      -(((2 * (rate h z - 1) / h : ℝ) : ℂ) * I) * m.aniso z
        - ((h^2 / (4 * z^3 * (rate h z)^2) * m.excess z : ℝ) : ℂ)
        + (((h^4 / (8 * z^5 * (rate h z)^2) + 3 * h^4 / (2 * z^5) : ℝ) : ℂ)) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        Complex.sub_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have hreal : 2 / h * (h^3 / (4 * z^3)) - h^2 / (4 * z^3 * (rate h z)^2) * 2 =
          h^4 / (8 * z^5 * (rate h z)^2) := by
        field_simp
        nlinarith only [h4]
      linear_combination hreal
    · simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have hcancel : -(2 / h * (3 * h^4 / (8 * z^4))) + 3 * h^3 / (4 * z^4) = 0 := by
        field_simp; ring
      linear_combination hcancel
  rw [← hkey]
  ring

/-- Elementary bound `2 (rate h z - 1) / h ≤ h / (4 m²)` for `0 < m ≤ z`. -/
theorem rate_sub_one_bound {z lo : ℝ} (hh : 0 < h) (hlo : 0 < lo) (hz : lo ≤ z) :
    2 * (rate h z - 1) / h ≤ h / (4 * lo^2) := by
  have hzpos : 0 < z := hlo.trans_le hz
  have hr1 : 1 ≤ rate h z := rate_one h z
  have hdiff : (rate h z - 1) * (rate h z + 1) = h^2 / (4 * z^2) := by
    rw [mul_comm, ← sq_sub_sq, rate_sq, q]; field_simp; ring
  have hrle : rate h z - 1 ≤ h^2 / (8 * z^2) := by
    have h2 : (2 : ℝ) * (rate h z - 1) ≤ (rate h z + 1) * (rate h z - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hr1)
    rw [mul_comm (rate h z + 1), hdiff] at h2
    have hhalf : h^2 / (4 * z^2) = 2 * (h^2 / (8 * z^2)) := by ring
    linarith only [h2, hhalf]
  calc 2 * (rate h z - 1) / h
      ≤ 2 * (h^2 / (8 * z^2)) / h := by gcongr
    _ = h / (4 * z^2) := by field_simp; ring
    _ ≤ h / (4 * lo^2) := by gcongr

/-- Explicit non-asymptotic lower bound on `e(s) + e(t)` at distinct areas `s ≠ t`
for small `h`: either `e(s) ≥ h⁵` already, or the exact complex-anisotropy
primitive forces `e(s) + e(t) ≥ (1/640) (t⁻³ - s⁻³)² h⁶`. -/
theorem two_slice_floor (hs : 0 < s) (ht : 0 < t)
    (hsmall : cost s t * h^3 ≤ 1)
    (hcap1 : 2 * h^5 + 2 * (cost s t)^2 * h^6 ≤ 1)
    (hcap2 : (h / (4 * (min s t)^2) * (√(5 * (2 * h^5 + 2 * (cost s t)^2 * h^6))) +
        h^2 / (4 * (min s t)^3) * (2 * h^5 + 2 * (cost s t)^2 * h^6) +
        2 * h^4 / (min s t)^5) * |t - s| + 3 * h^4 / (4 * (min s t)^4) ≤
      h^3 / 8 * |t⁻¹^3 - s⁻¹^3|) :
    min (h^5) ((t⁻¹^3 - s⁻¹^3)^2 / 640 * h^6) ≤ m.excess s + m.excess t := by
  have hh := m.hp
  have hlo : 0 < min s t := lt_min hs ht
  by_cases hbig : h^5 ≤ m.excess s
  · exact (min_le_left _ _).trans (by linarith [m.nonnegative ht])
  push_neg at hbig
  refine (min_le_right _ _).trans ?_
  set Emax := 2 * h^5 + 2 * (cost s t)^2 * h^6
  have hEmax_nn : 0 ≤ Emax := by positivity
  have hEslab : ∀ u ∈ slab s t, m.excess u ≤ Emax := by
    intro u hu
    have hup : 0 < u := hlo.trans_le hu.1
    have hcu : cost s u ≤ cost s t := by
      unfold cost
      have hmin : min s t ≤ min s u := le_min (min_le_left _ _) hu.1
      have hdist : |u - s| ≤ |t - s| := by
        rcases le_total s t with f | f
        · rw [slab, min_eq_left f, max_eq_right f] at hu
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr f)]
          exact sub_le_sub_right hu.2 _
        · rw [slab, min_eq_right f, max_eq_left f] at hu
          rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr f)]
          linarith [hu.1]
      gcongr
    have htr := m.transport hs hup ((mul_le_mul_of_nonneg_right hcu (by positivity)).trans hsmall)
    have hcsq : (cost s u)^2 ≤ (cost s t)^2 :=
      pow_le_pow_left₀ (cost_pos hs hup).le hcu 2
    calc m.excess u
        ≤ 2 * m.excess s + 2 * (cost s u)^2 * h^6 := htr
      _ ≤ 2 * h^5 + 2 * (cost s t)^2 * h^6 := by
          gcongr
  have hZslab : ∀ u ∈ slab s t, ‖m.aniso u‖ ≤ √(5 * Emax) := by
    intro u hu
    have hup : 0 < u := hlo.trans_le hu.1
    have heu : m.excess u ≤ Emax := hEslab u hu
    have he1 : m.excess u ≤ 1 := heu.trans hcap1
    have henn : 0 ≤ m.excess u := m.nonnegative hup
    have hsq : ‖m.aniso u‖^2 ≤ 5 * Emax := by
      calc ‖m.aniso u‖^2
          ≤ (m.excess u)^2 + 4 * m.excess u := m.aniso_norm_sq hup
        _ ≤ m.excess u + 4 * m.excess u := by nlinarith
        _ = 5 * m.excess u := by ring
        _ ≤ 5 * Emax := by linarith
    exact Real.le_sqrt_of_sq_le hsq
  set Dbound := h / (4 * (min s t)^2) * √(5 * Emax) +
      h^2 / (4 * (min s t)^3) * Emax + 2 * h^4 / (min s t)^5
  have hDslab : ∀ u ∈ slab s t,
      ‖Complex.exp (((2 * u / h : ℝ) : ℂ) * I) *
        (-(((2 * (rate h u - 1) / h : ℝ) : ℂ) * I) * m.aniso u
          - ((h^2 / (4 * u^3 * (rate h u)^2) * m.excess u : ℝ) : ℂ)
          + (((h^4 / (8 * u^5 * (rate h u)^2) + 3 * h^4 / (2 * u^5) : ℝ) : ℂ)))‖ ≤ Dbound := by
    intro u hu
    have hup : 0 < u := hlo.trans_le hu.1
    have hr1 : 1 ≤ rate h u := rate_one h u
    have hrpos : 0 < rate h u := rate_pos h u
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr1)) hh.le)]
      exact mul_le_mul (rate_sub_one_bound hh hlo hu.1) (hZslab u hu) (norm_nonneg _) (by positivity)
    · rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (m.nonnegative hup))]
      have hden : 4 * (min s t)^3 ≤ 4 * u^3 * (rate h u)^2 := by
        calc 4 * (min s t)^3 ≤ 4 * u^3 := by gcongr; exact hu.1
          _ ≤ 4 * u^3 * (rate h u)^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr1)
      exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        (hEslab u hu) (m.nonnegative hup) (by positivity)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hr2 : (1 : ℝ) ≤ (rate h u)^2 := one_le_pow₀ hr1
      have h1 : h^4 / (8 * u^5 * (rate h u)^2) ≤ h^4 / (8 * (min s t)^5) := by
        have hden : 8 * (min s t)^5 ≤ 8 * u^5 * (rate h u)^2 := by
          calc 8 * (min s t)^5 ≤ 8 * u^5 := by gcongr; exact hu.1
            _ ≤ 8 * u^5 * (rate h u)^2 := le_mul_of_one_le_right (by positivity) hr2
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have h2 : 3 * h^4 / (2 * u^5) ≤ 3 * h^4 / (2 * (min s t)^5) := by
        gcongr; exact hu.1
      have hsum : h^4 / (8 * (min s t)^5) + 3 * h^4 / (2 * (min s t)^5) ≤ 2 * h^4 / (min s t)^5 := by
        have hpos5 : 0 ≤ h^4 / (min s t)^5 := by positivity
        linarith only [hpos5,
          show h^4 / (8 * (min s t)^5) = (1 / 8) * (h^4 / (min s t)^5) by ring,
          show 3 * h^4 / (2 * (min s t)^5) = (3 / 2) * (h^4 / (min s t)^5) by ring,
          show 2 * h^4 / (min s t)^5 = 2 * (h^4 / (min s t)^5) by ring]
      linarith only [h1, h2, hsum]
  have hmvt := (convex_Icc (min s t) (max s t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (m.shifted_deriv (hlo.trans_le hu.1)).hasDerivWithinAt)
    hDslab (left_end s t) (right_end s t)
  rw [Real.norm_eq_abs] at hmvt
  -- Extract lower bound on ‖Z(t)‖ + ‖Z(s)‖ from the endpoint difference of `shifted`.
  set pt := Complex.exp (((2 * t / h : ℝ) : ℂ) * I)
  set ps := Complex.exp (((2 * s / h : ℝ) : ℂ) * I)
  have hpt : ‖pt‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hps : ‖ps‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  set qt := pt * (((h^3 / (4 * t^3) : ℝ) : ℂ) * I)
  set qs := ps * (((h^3 / (4 * s^3) : ℝ) : ℂ) * I)
  have hqdiff : h^3 / 4 * |t⁻¹^3 - s⁻¹^3| ≤ ‖qt - qs‖ := by
    have hqt : ‖qt‖ = h^3 / (4 * t^3) := by
      dsimp only [qt]
      rw [norm_mul, hpt, one_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hqs : ‖qs‖ = h^3 / (4 * s^3) := by
      dsimp only [qs]
      rw [norm_mul, hps, one_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hrev := abs_norm_sub_norm_le qt qs
    rw [hqt, hqs] at hrev
    have hid : h^3 / (4 * t^3) - h^3 / (4 * s^3) = h^3 / 4 * (t⁻¹^3 - s⁻¹^3) := by
      rw [inv_pow, inv_pow]; field_simp
    rw [hid, abs_mul, abs_of_pos (by positivity)] at hrev
    exact hrev
  have hdecomp : qs - qt = (m.shifted t - m.shifted s)
      - pt * m.aniso t + ps * m.aniso s
      + pt * ((3 * h^4 / (8 * t^4) : ℝ) : ℂ)
      - ps * ((3 * h^4 / (8 * s^4) : ℝ) : ℂ) := by
    unfold shifted; dsimp only [pt, ps, qt, qs]; ring
  have htail : ‖pt * ((3 * h^4 / (8 * t^4) : ℝ) : ℂ)‖ +
      ‖ps * ((3 * h^4 / (8 * s^4) : ℝ) : ℂ)‖ ≤ 3 * h^4 / (4 * (min s t)^4) := by
    rw [norm_mul, hpt, one_mul, norm_mul, hps, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have h1 : 3 * h^4 / (8 * t^4) ≤ 3 * h^4 / (8 * (min s t)^4) := by gcongr; exact min_le_right _ _
    have h2 : 3 * h^4 / (8 * s^4) ≤ 3 * h^4 / (8 * (min s t)^4) := by gcongr; exact min_le_left _ _
    linarith [show 3 * h^4 / (8 * (min s t)^4) + 3 * h^4 / (8 * (min s t)^4) =
      3 * h^4 / (4 * (min s t)^4) by ring]
  have hZsum : h^3 / 4 * |t⁻¹^3 - s⁻¹^3| ≤
      Dbound * |t - s| + ‖m.aniso t‖ + ‖m.aniso s‖ + 3 * h^4 / (4 * (min s t)^4) := by
    have h1 : ‖qt - qs‖ = ‖qs - qt‖ := norm_sub_rev qt qs
    rw [h1, hdecomp] at hqdiff
    have htri : ‖(m.shifted t - m.shifted s) - pt * m.aniso t + ps * m.aniso s +
        pt * ((3 * h^4 / (8 * t^4) : ℝ) : ℂ) - ps * ((3 * h^4 / (8 * s^4) : ℝ) : ℂ)‖ ≤
        ‖m.shifted t - m.shifted s‖ + ‖pt * m.aniso t‖ + ‖ps * m.aniso s‖ +
        ‖pt * ((3 * h^4 / (8 * t^4) : ℝ) : ℂ)‖ + ‖ps * ((3 * h^4 / (8 * s^4) : ℝ) : ℂ)‖ := by
      calc _ ≤ ‖(m.shifted t - m.shifted s) - pt * m.aniso t + ps * m.aniso s +
              pt * ((3 * h^4 / (8 * t^4) : ℝ) : ℂ)‖ +
            ‖ps * ((3 * h^4 / (8 * s^4) : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖(m.shifted t - m.shifted s) - pt * m.aniso t + ps * m.aniso s‖ +
            ‖pt * ((3 * h^4 / (8 * t^4) : ℝ) : ℂ)‖ +
            ‖ps * ((3 * h^4 / (8 * s^4) : ℝ) : ℂ)‖ := by linarith [norm_add_le ((m.shifted t - m.shifted s) - pt * m.aniso t + ps * m.aniso s) (pt * ((3 * h^4 / (8 * t^4) : ℝ) : ℂ))]
        _ ≤ ‖(m.shifted t - m.shifted s) - pt * m.aniso t‖ + ‖ps * m.aniso s‖ +
            ‖pt * ((3 * h^4 / (8 * t^4) : ℝ) : ℂ)‖ +
            ‖ps * ((3 * h^4 / (8 * s^4) : ℝ) : ℂ)‖ := by linarith [norm_add_le ((m.shifted t - m.shifted s) - pt * m.aniso t) (ps * m.aniso s)]
        _ ≤ ‖m.shifted t - m.shifted s‖ + ‖pt * m.aniso t‖ + ‖ps * m.aniso s‖ +
            ‖pt * ((3 * h^4 / (8 * t^4) : ℝ) : ℂ)‖ +
            ‖ps * ((3 * h^4 / (8 * s^4) : ℝ) : ℂ)‖ := by linarith [norm_sub_le (m.shifted t - m.shifted s) (pt * m.aniso t)]
    rw [norm_mul, hpt, one_mul, norm_mul, hps, one_mul] at htri
    linarith
  have hZlb : h^3 / 8 * |t⁻¹^3 - s⁻¹^3| ≤ ‖m.aniso t‖ + ‖m.aniso s‖ := by
    have : h^3 / 4 * |t⁻¹^3 - s⁻¹^3| - h^3 / 8 * |t⁻¹^3 - s⁻¹^3| =
        h^3 / 8 * |t⁻¹^3 - s⁻¹^3| := by ring
    linarith
  have hZt : ‖m.aniso t‖^2 ≤ 5 * m.excess t := by
    have he1 : m.excess t ≤ 1 := (hEslab t (right_end s t)).trans hcap1
    have henn := m.nonnegative ht
    nlinarith only [m.aniso_norm_sq ht, he1, henn]
  have hZs : ‖m.aniso s‖^2 ≤ 5 * m.excess s := by
    have he1 : m.excess s ≤ 1 := (hEslab s (left_end s t)).trans hcap1
    have henn := m.nonnegative hs
    nlinarith only [m.aniso_norm_sq hs, he1, henn]
  have hsq : (h^3 / 8 * |t⁻¹^3 - s⁻¹^3|)^2 ≤ 10 * (m.excess s + m.excess t) := by
    have h1 := pow_le_pow_left₀ (by positivity) hZlb 2
    have h2 : (‖m.aniso t‖ + ‖m.aniso s‖)^2 ≤ 2 * (‖m.aniso t‖^2 + ‖m.aniso s‖^2) := by
      nlinarith only [sq_nonneg (‖m.aniso t‖ - ‖m.aniso s‖)]
    nlinarith only [h1, h2, hZt, hZs]
  have hrew : (h^3 / 8 * |t⁻¹^3 - s⁻¹^3|)^2 = (t⁻¹^3 - s⁻¹^3)^2 / 64 * h^6 := by
    rw [mul_pow, sq_abs]; ring
  linarith only [hsq, hrew]

end Moments

/-- Exact time-locking / disjoint-domains theorem at `p ≥ 5`: no quantum wave
history can belong to the `k^p`-instantaneous regularity domain at two distinct
positive cosmic areas `s ≠ t`. -/
theorem Waves.disjoint_five (w : Waves) {p : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) (hp : 5 ≤ p) :
    ¬(budget p (fun n => (w n).excess s) ∧ budget p (fun n => (w n).excess t)) := by
  rintro ⟨hws, hwt⟩
  have h5s : budget 5 (fun n => (w n).excess s) := hws.lower hp
  have h5t : budget 5 (fun n => (w n).excess t) := hwt.lower hp
  have h5sum : Summable (fun n => ((w n).excess s + (w n).excess t) / (tick n)^5) := by
    have hs' := (budget.nat (a := 5)).mp h5s
    have ht' := (budget.nat (a := 5)).mp h5t
    simpa only [add_div] using hs'.add ht'
  have hne3 : t⁻¹^3 - s⁻¹^3 ≠ 0 := by
    intro heq
    have hpos3 : 0 < t⁻¹^2 + t⁻¹ * s⁻¹ + s⁻¹^2 := by
      have := inv_pos.mpr ht; have := inv_pos.mpr hs; positivity
    have hfac : (t⁻¹ - s⁻¹) * (t⁻¹^2 + t⁻¹ * s⁻¹ + s⁻¹^2) = 0 := by
      linarith only [heq, show t⁻¹^3 - s⁻¹^3 = (t⁻¹ - s⁻¹) * (t⁻¹^2 + t⁻¹ * s⁻¹ + s⁻¹^2) by ring]
    have hinv : t⁻¹ = s⁻¹ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos3.ne')
    exact hne (inv_injective hinv.symm)
  have hgap : 0 < |t⁻¹^3 - s⁻¹^3| := abs_pos.mpr hne3
  set c := (t⁻¹^3 - s⁻¹^3)^2 / 640
  have hc : 0 < c := by dsimp only [c]; positivity
  have hlo : 0 < min s t := lt_min hs ht
  have hev1 : ∀ᶠ n in atTop, cost s t * (tick n)^3 ≤ 1 := by
    have hl : Tendsto (fun n => cost s t * (tick n)^3) atTop (𝓝 0) := by
      simpa using (small_tick.pow 3).const_mul (cost s t)
    exact (hl.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  have hev2 : ∀ᶠ n in atTop, 2 * (tick n)^5 + 2 * (cost s t)^2 * (tick n)^6 ≤ 1 := by
    have hl : Tendsto (fun n => 2 * (tick n)^5 + 2 * (cost s t)^2 * (tick n)^6) atTop (𝓝 0) := by
      simpa using ((small_tick.pow 5).const_mul 2).add ((small_tick.pow 6).const_mul (2 * (cost s t)^2))
    exact (hl.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  -- Divide the `hcap2` inequality by `(tick n)^3` to see its LHS tends to 0 while RHS is constant > 0!
  have hev3 : ∀ᶠ n in atTop,
      ((tick n) / (4 * (min s t)^2) * (√(5 * (2 * (tick n)^5 + 2 * (cost s t)^2 * (tick n)^6))) +
        (tick n)^2 / (4 * (min s t)^3) * (2 * (tick n)^5 + 2 * (cost s t)^2 * (tick n)^6) +
        2 * (tick n)^4 / (min s t)^5) * |t - s| + 3 * (tick n)^4 / (4 * (min s t)^4) ≤
      (tick n)^3 / 8 * |t⁻¹^3 - s⁻¹^3| := by
    have hq : Tendsto (fun n =>
        (1 / (4 * (min s t)^2) * √(5 * (2 * (tick n) + 2 * (cost s t)^2 * (tick n)^2)) +
          1 / (4 * (min s t)^3) * (2 * (tick n)^4 + 2 * (cost s t)^2 * (tick n)^5) +
          2 * (tick n) / (min s t)^5) * |t - s| + 3 * (tick n) / (4 * (min s t)^4))
        atTop (𝓝 0) := by
      have ha : Tendsto (fun n => √(5 * (2 * tick n + 2 * (cost s t)^2 * (tick n)^2))) atTop (𝓝 0) := by
        simpa using (((small_tick.const_mul 2).add ((small_tick.pow 2).const_mul (2 * (cost s t)^2))).const_mul 5).sqrt
      have hb : Tendsto (fun n => 2 * (tick n)^4 + 2 * (cost s t)^2 * (tick n)^5) atTop (𝓝 0) := by
        simpa using ((small_tick.pow 4).const_mul 2).add ((small_tick.pow 5).const_mul (2 * (cost s t)^2))
      have h1 := ((ha.const_mul (1 / (4 * (min s t)^2))).add
        (hb.const_mul (1 / (4 * (min s t)^3)))).add
        ((small_tick.const_mul 2).div_const ((min s t)^5))
      have h2 := (h1.mul_const |t - s|).add ((small_tick.const_mul 3).div_const (4 * (min s t)^4))
      simpa using h2
    filter_upwards [hq.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < |t⁻¹^3 - s⁻¹^3| / 8))] with n hn
    have hp_n := tick_pos n
    have hmul := mul_le_mul_of_nonneg_left hn.le (pow_pos hp_n 3).le
    have hsqrt : (tick n)^2 * √(5 * (2 * tick n + 2 * (cost s t)^2 * (tick n)^2)) =
        √(5 * (2 * (tick n)^5 + 2 * (cost s t)^2 * (tick n)^6)) := by
      calc (tick n)^2 * √(5 * (2 * tick n + 2 * (cost s t)^2 * (tick n)^2))
          = √(((tick n)^2)^2) * √(5 * (2 * tick n + 2 * (cost s t)^2 * (tick n)^2)) := by
              rw [Real.sqrt_sq (pow_nonneg hp_n.le 2)]
        _ = √(((tick n)^2)^2 * (5 * (2 * tick n + 2 * (cost s t)^2 * (tick n)^2))) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = _ := by congr 1; ring
    have hrewrite : (tick n)^3 *
        ((1 / (4 * (min s t)^2) * √(5 * (2 * tick n + 2 * (cost s t)^2 * (tick n)^2)) +
          1 / (4 * (min s t)^3) * (2 * (tick n)^4 + 2 * (cost s t)^2 * (tick n)^5) +
          2 * (tick n) / (min s t)^5) * |t - s| + 3 * (tick n) / (4 * (min s t)^4)) =
        ((tick n) / (4 * (min s t)^2) * √(5 * (2 * (tick n)^5 + 2 * (cost s t)^2 * (tick n)^6)) +
          (tick n)^2 / (4 * (min s t)^3) * (2 * (tick n)^5 + 2 * (cost s t)^2 * (tick n)^6) +
          2 * (tick n)^4 / (min s t)^5) * |t - s| + 3 * (tick n)^4 / (4 * (min s t)^4) := by
      rw [← hsqrt]; ring
    rw [hrewrite] at hmul
    linarith
  have hev4 : ∀ᶠ n in atTop, c * tick n ≤ 1 := by
    have hl : Tendsto (fun n => c * tick n) atTop (𝓝 0) := by
      simpa using small_tick.const_mul c
    exact (hl.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  -- Compare with the harmonic series `c * tick n`, contradicting `no_tick`!
  apply no_tick
  have hcomp : Summable (fun n => c * tick n) := by
    apply Summable.of_norm_bounded_eventually_nat h5sum
    filter_upwards [hev1, hev2, hev3, hev4] with n h1 h2 h3 h4
    have hp_n := tick_pos n
    have hfl := (w n).two_slice_floor hs ht h1 h2 h3
    have hmin : c * (tick n)^6 ≤ min ((tick n)^5) (c * (tick n)^6) := by
      refine le_min ?_ le_rfl
      calc c * (tick n)^6 = (c * tick n) * (tick n)^5 := by ring
        _ ≤ 1 * (tick n)^5 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = (tick n)^5 := one_mul _
    have hle : c * (tick n)^6 ≤ (w n).excess s + (w n).excess t := hmin.trans hfl
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hc hp_n)]
    exact (div_le_div_of_nonneg_right hle (pow_pos hp_n 5).le).trans_eq' (by field_simp)
  exact (hcomp.mul_left c⁻¹).congr (fun n => by field_simp)

end ModularTime.Gowdy
