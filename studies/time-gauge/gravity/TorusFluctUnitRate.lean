import TorusFluctUnitPrice

/-! # A first energy moment suffices for uniform smallness of the residual -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open AntiWick.Infinite (vacuum_unit law analyze diagonal diagonal_integrable resolution_sq)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Noise (meter meter_value spectator spectator_update spectator_nonnegative spectator_le
  shear_expansion energy erase times times_mean)

variable {s c A T t B C : ℝ} {u : Atlas s c} {window : Window u A}
  {j : Fin 5} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

private theorem exponent_identity {h : ℝ} (hh : 0 < h) (B C : ℝ) :
    C * h ^ ((1:ℝ)/8) * (2 * h ^ ((9:ℝ)/10) + B * h ^ ((9:ℝ)/10)) / h =
      C * (2+B) * h ^ ((1:ℝ)/40) := by
  rw [div_eq_iff hh.ne']
  calc
    _ = C * (2+B) * (h ^ ((1:ℝ)/8) * h ^ ((9:ℝ)/10)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hh,show (1:ℝ)/8+9/10 = 1/40+1 by norm_num,
        Real.rpow_add hh,Real.rpow_one,mul_assoc (C * (2+B))]

/-- Dividing by Planck's constant leaves the strictly positive exponent
1/8 + 9/10 - 1 = 1/40, using only the mean energy of the full state. -/
theorem unitMeterCost_rate (j : Fin 5) (hc : 0 ≤ C) (hh : β.hbar ≤ 1) {x : Space}
    (hx : ‖x‖ = 1)
    (he : expect (meter β ρ window t).op x ≤ B * β.hbar ^ ((9:ℝ)/10)) :
    |expect (unitMeterCost C β ρ window j t).op x / β.hbar| ≤
      C * (2+B) * β.hbar ^ ((1:ℝ)/40) := by
  have hp := β.hbar_pos
  have hu := unitMeterCost_expect (β:=β) (ρ:=ρ) (window:=window) (j:=j) (t:=t) hc x
  have hn : 0 ≤ expect (unitMeterCost C β ρ window j t).op x :=
    AntiWick.Infinite.operator_positive _ _ _ (unitMeterCost_nonneg hc) x
  have hq : β.hbar ≤ β.hbar ^ ((9:ℝ)/10) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hp hh (by norm_num : (9:ℝ)/10 ≤ 1)
  rw [hx,one_pow,mul_one] at hu
  rw [abs_of_nonneg (div_nonneg hn hp.le),← exponent_identity hp B C]
  exact div_le_div_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hq (by norm_num)) he) (by positivity))) hp.le

variable {frame : ℝ → ScaleTT.Frame}

/-- Uniformity in clock time is inherited directly from the energy bound. -/
theorem unitMeterCost_small (j : Fin 5) (hc : 0 ≤ C)
    (hh : Tendsto (fun h => (frame h).hbar) (𝓝[>] (0:ℝ)) (𝓝 0))
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      expect (meter (frame h) ρ window t).op (fockPath (frame h) ρ window vacuum t) ≤
        B * (frame h).hbar ^ ((9:ℝ)/10)) :
    UniformZero (𝓝[>] (0:ℝ)) T (fun h t =>
      expect (unitMeterCost C (frame h) ρ window j t).op
        (fockPath (frame h) ρ window vacuum t) / (frame h).hbar) := by
  have hl : Tendsto (fun h => C * (2+B) * (frame h).hbar ^ ((1:ℝ)/40))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1:ℝ)/40 ≠ 0),mul_zero] using
      (hh.rpow_const (Or.inr (by norm_num : 0 ≤ (1:ℝ)/40))).const_mul (C * (2+B))
  intro ε hε
  filter_upwards [he,hh.eventually (gt_mem_nhds zero_lt_one),hl.eventually (gt_mem_nhds hε)]
    with h hE h1 hε' t ht
  have hx : ‖fockPath (frame h) ρ window vacuum t‖ = 1 := by
    change ‖clockU (frame h) ρ window t vacuum‖ = 1
    rw [LinearIsometryEquiv.norm_map,vacuum_unit]
  exact (unitMeterCost_rate j hc h1.le hx (hE t ht)).trans_lt hε'

#print axioms unitMeterCost_rate
#print axioms unitMeterCost_small

end ADM.Quantum.Osgood.Fluct
