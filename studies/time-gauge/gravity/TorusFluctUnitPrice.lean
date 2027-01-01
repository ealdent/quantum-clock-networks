import TorusFluctUnitClock
import TorusFluctFields
import TorusFluctShear

/-! # An affine spectator cost matching the exact shear expansion -/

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

/-- Normalize the energy by the frame's Planck constant before using
the sublinear power bound. Only a first moment will be needed. -/
theorem shear_price_bound {m e : ℝ} (hm : 0 < m) (he : 0 ≤ e) :
    m ^ ((9:ℝ)/4) + m * e ^ ((5:ℝ)/8) ≤
    (m^2) ^ ((1:ℝ)/8) * (2*m^2 + e) := by
  let r := e / m^2
  have hr : 0 ≤ r := by unfold r; positivity
  have hb : r ^ ((5:ℝ)/8) ≤ 1 + r := by
    rcases le_total r 1 with h|h
    · exact (Real.rpow_le_one hr h (by norm_num)).trans (le_add_of_nonneg_right hr)
    exact (Real.rpow_le_self_of_one_le h (by norm_num)).trans (le_add_of_nonneg_left zero_le_one)
  have eq : m * e ^ ((5:ℝ)/8) = m ^ ((9:ℝ)/4) * r ^ ((5:ℝ)/8) := by
    unfold r
    rw [Real.div_rpow he (sq_nonneg _),← Real.rpow_natCast_mul hm.le,
      show (9:ℝ)/4 = 1 + ↑(2:ℕ) * ((5:ℝ)/8) by norm_num,
      Real.rpow_add hm,Real.rpow_one,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  rw [eq]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ m ^ ((9:ℝ)/4)))).trans_eq ?_
  rw [← Real.rpow_natCast_mul hm.le,
    show (9:ℝ)/4 = ↑(2:ℕ) * ((1:ℝ)/8) + ↑(2:ℕ) by norm_num,
    Real.rpow_add hm,Real.rpow_natCast]
  unfold r
  field_simp
  ring

private def offsetProbe (i : AllMode) (r : ℝ) (P : Probe AllMode) : Probe AllMode where
  value z := r + P.value (Function.update z i 0)
  measurable := measurable_const.add (P.measurable.comp
    ((measurable_update' (a:=i) (X:=fun _ => ℂ)).comp (measurable_id.prodMk measurable_const)))
  cap := |r| + P.cap
  bounded _ := (abs_add_le _ _).trans (add_le_add le_rfl (P.bounded _))

private theorem offsetProbe_expect {i : AllMode} {P : Probe AllMode}
    (hp : ∀ z, P.value (Function.update z i 0) ≤ P.value z) (r : ℝ) (x : Space) :
    expect (offsetProbe i r P).op x ≤ r * ‖x‖^2 + expect P.op x := by
  have hn := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (analyze AllMode x))).mp (Lp.memLp _)
  have hg (G : Probe AllMode) := diagonal_integrable G.value G.measurable G.bounded x
  rw [expect,expect,Probe.op,Probe.op,diagonal,diagonal,Complex.ofReal_re,Complex.ofReal_re,
    ← resolution_sq,← integral_const_mul,← integral_add (hn.const_mul r) (hg P)]
  refine integral_mono (hg _) ((hn.const_mul r).add'' (hg P)) fun z => ?_
  rw [offsetProbe]
  dsimp only
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hp z) (sq_nonneg _))

def unitMeterCost (C : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (window : Window u A) (j : Fin 5) (t : ℝ) : Probe AllMode :=
  times (C * β.hbar ^ ((1:ℝ)/8))
    (offsetProbe (.inl j) (2 * β.hbar) (meter β ρ window t))

theorem unitMeterCost_value (z : AllMode → ℂ) :
    (unitMeterCost C β ρ window j t).value z =
      C * β.hbar ^ ((1:ℝ)/8) * (2 * β.hbar + spectator β ρ window j t z) := by
  simp only [unitMeterCost,times,offsetProbe,meter_value,spectator,erase]

theorem unitMeterCost_nonneg (hc : 0 ≤ C) (z : AllMode → ℂ) :
    0 ≤ (unitMeterCost C β ρ window j t).value z := by
  have := β.hbar_pos
  have := spectator_nonnegative β ρ window j t z
  rw [unitMeterCost_value]
  positivity

theorem unitMeterCost_update (z : AllMode → ℂ) (v : ℂ) :
    (unitMeterCost C β ρ window j t).value (Function.update z (.inl j) v) =
      (unitMeterCost C β ρ window j t).value z := by
  rw [unitMeterCost_value,unitMeterCost_value,spectator_update]

theorem unitMeterCost_expect (hc : 0 ≤ C) (x : Space) :
    expect (unitMeterCost C β ρ window j t).op x ≤
      C * β.hbar ^ ((1:ℝ)/8) * (2 * β.hbar * ‖x‖^2 + expect (meter β ρ window t).op x) := by
  have := β.hbar_pos
  rw [unitMeterCost,times_mean]
  refine mul_le_mul_of_nonneg_left (offsetProbe_expect (fun z => ?_) _ _) (by positivity)
  rw [meter_value,meter_value]
  exact spectator_le β ρ window j t z

#print axioms shear_price_bound
#print axioms unitMeterCost_expect
#print axioms unitMeterCost_update
#print axioms unitMeterCost_nonneg

end ADM.Quantum.Osgood.Fluct
