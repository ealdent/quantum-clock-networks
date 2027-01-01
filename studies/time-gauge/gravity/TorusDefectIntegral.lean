import TorusDefectPhaseSquare

/-! # A finite frequency interval tests arbitrary tails, including aliases -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open MeasureTheory
open scoped Interval

theorem phase_cont (x y : ℝ) :
    Continuous (fun θ => ‖exponential θ x - exponential θ y‖^2) := by
  simp only [phase_square]
  fun_prop

theorem calc_integral {x y : ℝ} (h : x-y ≠ 0) (M : ℝ) :
    (∫ θ in (0:ℝ)..M, ‖exponential θ x - exponential θ y‖^2) =
      2*M - 2*(Real.sin (M*(x-y))/(x-y)) := by
  let f (z : ℝ) := 2*z - 2*(Real.sin (z*(x-y))/(x-y))
  have hd (θ : ℝ) : HasDerivAt f (‖exponential θ x - exponential θ y‖^2) θ := by
    rw [phase_square]
    have h1 := (hasDerivAt_id' θ).const_mul (2:ℝ)
    have h2 := (((hasDerivAt_id' θ).mul_const (x-y)).sin.div_const (x-y)).const_mul 2
    convert h1.sub h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((phase_cont _ _).intervalIntegrable _ _)]
  simp [f]

theorem integrated {x y δ : ℝ} (hd : 0 < δ) (h : δ ≤ |x-y|) :
    2/δ ≤ ∫ θ in (0:ℝ)..2/δ, ‖exponential θ x - exponential θ y‖^2 := by
  have hn := hd.trans_le h
  rw [calc_integral (abs_pos.mp hn)]
  have hs : Real.sin (2/δ * (x-y))/(x-y) ≤ 1/δ := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_div]
    gcongr
    exact Real.abs_sin_le_one _
  linear_combination 2 * hs

#print axioms calc_integral
#print axioms integrated

end ADM.Quantum.TorusAtlas.Clip.Defect
