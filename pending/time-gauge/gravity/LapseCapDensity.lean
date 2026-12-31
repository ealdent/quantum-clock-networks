import LapseCapSmear

/-! # A bounded volume insertion with bounded nonvanishing kinetic density -/
noncomputable section
namespace ADM.LapseShell.Cap
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace Torus Budget Quantum
open scoped Real
set_option maxRecDepth 3400
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {out : R → R → Torus.State μ F} {κ : ℝ}

def a (r : ℝ) := (1 + r)⁻¹

def c (r : ℝ) := r * a r ^ 4

theorem a_pos {r : ℝ} (hr : 0 ≤ r) : 0 < a r := by unfold a; positivity

theorem a_le {r : ℝ} (hr : 0 ≤ r) : a r ≤ 1 := by
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right hr)

theorem c_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ c r := mul_nonneg hr (by positivity)

theorem c_le {r : ℝ} (hr : 0 ≤ r) : c r ≤ 1 := by
  have hx := a_pos hr
  have h : c r = (1 - a r) * a r ^ 3 := by
    unfold c a
    have h1 : 0 < 1 + r := by positivity
    field_simp
    ring
  rw [h]
  exact mul_le_one₀ (by linarith) (by positivity) (pow_le_one₀ hx.le (a_le hr))

theorem c_zero {r : ℝ} (hr : 0 ≤ r) : c r = 0 ↔ r = 0 :=
  mul_eq_zero.trans (or_iff_left (pow_ne_zero 4 (a_pos hr).ne'))

structure Density (Ω : Type) [MeasurableSpace Ω] where
  v : Ω → Cell → ℝ
  measurable : Measurable (Function.uncurry v)
  nn : ∀ z, ∀ᵐ x ∂ν, 0 ≤ v z x

variable (d : Density Ω)

theorem Density.meas (z : Ω) : Measurable (d.v z) :=
  d.measurable.comp (measurable_const.prodMk measurable_id)

def cap (z : Ω) : UnitField where
  f x := a (d.v z x)
  meas := (measurable_const.add (d.meas z)).inv
  pos := (d.nn z).mono fun _ h => (a_pos h).le
  one := (d.nn z).mono fun _ h => a_le h

def charge (z : Ω) : UnitField where
  f x := c (d.v z x)
  meas := (d.meas z).mul ((cap d z).meas.pow_const 4)
  pos := (d.nn z).mono fun _ h => c_nonneg h
  one := (d.nn z).mono fun _ h => c_le h

theorem cap_pos (z : Ω) : 0 < smear (cap d z) 1 := by
  refine lt_of_le_of_ne (smear_nonneg _) fun h => ?_
  obtain ⟨x,hx,hy⟩ := ((d.nn z).and ((smear_zero _).mp h.symm)).exists
  exact (a_pos hx).ne' hy

def posTest (z : Ω) : Volume where
  A := smear (cap d z)
  bound := 1
  pos := cap_pos d z
  cs p := by simpa using smear_cs (cap d z) p

theorem charge_zero (z : Ω) :
    smear (charge d z) 1 = 0 ↔ ∀ᵐ x ∂ν, d.v z x = 0 := by
  rw [smear_zero]
  exact eventually_congr ((d.nn z).mono fun _ h => c_zero h)
#print axioms a_pos
#print axioms a_le
#print axioms c_nonneg
#print axioms c_le
#print axioms c_zero
#print axioms Density.meas
#print axioms cap_pos
#print axioms charge_zero

end ADM.LapseShell.Cap
