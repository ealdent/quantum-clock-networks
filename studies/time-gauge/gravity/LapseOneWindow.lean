import LapseCapExposure
import LapsePhaseCut

/-! # Finding a bounded signed window for every nonzero lapse -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory Torus TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3600
open Cap (Density smear cap charge sample ν Cell)
open LocalHessian (Lattice)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {d : Density Ω} {l p e : R} {κ r : ℝ} {k : Lattice}
/-- A unit window supported on a sign region of the lapse, with an
arbitrary real orientation r. -/
structure Window (l e : R) (r : ℝ) : Prop where
  small : ∀ x, |eval x e| ≤ 1
  sign : ∀ x, eval x e ≠ 0 → 0 < r * eval x l

theorem window_cut (l : R) (r : ℝ) : Window l (Phase.cut l r) r := by
  refine ⟨fun x => ?_,fun _ h => Phase.cut_sign h⟩
  rw [Phase.cut_eval,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem locate {x : Point} (h : eval x l ≠ 0) : ∃ e r, Window l e r ∧ eval x e = 1 := by
  let r := (eval x l)⁻¹
  refine ⟨_,r,window_cut l _,?_⟩
  rw [Phase.cut_eval]
  apply Real.smoothTransition.one_of_one_le
  have hr : r * eval x l = 1 := inv_mul_cancel₀ h
  linarith

theorem Window.product (h : Window l e r) (g : R) (x : Point) :
    0 ≤ r * eval x (l*(g*e)*(g*e)) := by
  rw [map_mul,map_mul,map_mul,mul_assoc (eval x l),← mul_assoc]
  by_cases hx : eval x e = 0
  · simp [hx]
  exact mul_nonneg (h.sign _ hx).le (mul_self_nonneg _)

theorem Window.charge (h : Window l e r) (d : Density Ω) (z : Ω) (g : R) :
    0 ≤ r * smear (Cap.charge d z) (l*(g*e)*(g*e)) := by
  change 0 ≤ r * ∫ x, sample _ x * (Cap.charge d z).f x ∂ν
  rw [← integral_const_mul]
  apply integral_nonneg_of_ae
  filter_upwards [(Cap.charge d z).pos] with x hx
  rw [← mul_assoc]
  exact mul_nonneg (h.product g (Cap.loc x)) hx

theorem Window.sign_sq (h : Window l e r) (x : Point) (hx : eval x e ≠ 0) :
    0 < r * eval x (l*e*e) := by
  rw [map_mul,map_mul,mul_assoc (eval x l),← mul_assoc]
  exact mul_pos (h.sign _ hx) (mul_self_pos.mpr hx)

theorem Window.nonneg_sq (h : Window l e r) (x : Point) :
    0 ≤ r * eval x (l*e*e) := by
  simpa only [one_mul] using h.product 1 x
#print axioms window_cut
#print axioms locate
#print axioms Window.product
#print axioms Window.charge
#print axioms Window.sign_sq
#print axioms Window.nonneg_sq

end ADM.LapseShell.One
