import LapsePairParallel

/-! # The weak ADM bracket forces a vanishing structure shift -/
noncomputable section
namespace ADM.LapseShell.Dual
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real
set_option maxRecDepth 3500
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} (P : Patch l m)
open Wheeler
variable {q : Cap.Ensemble Ω} {κ β : ℝ}

def variation (q : Cap.Ensemble Ω) (l m : R) (z : Ω) :=
  Motion.L (region.read (q.metricAt z) (Cap.current l m))

omit [MeasurableSpace Ω] in
theorem density_bound (v : Ω → R) :
    MeasureBound (fun z => Smooth.density (v z)) (fun z => Motion.L (v z)) := by
  intro z p b _ hp
  change |avg (p * v z)| ≤ Motion.L (v z) * b
  rw [mul_comm (Motion.L (v z))]
  exact (Motion.L_mean (p * v z)).trans (Motion.L_mul hp (v z))

theorem current_bound (q : Cap.Ensemble Ω) (l m : R) :
    MeasureBound (q.D l m) (variation q l m) :=
  density_bound (fun z => region.read (q.metricAt z) (Cap.current l m))

/-- The actual spatial variation of the bounded ADM insertion. A first
moment of its spatial L² norm in this state suffices. -/
theorem metric (hx : u.ψ.val ≠ 0) (h : One.Acts u q)
    (hl : Contact u q.volume l κ) (hm : Contact u q.volume m κ)
    (ha : Matched l m u) (hk : κ ≠ 0)
    (hs : Spatial u l m q.A (q.D l m) β)
    (hi : Integrable (fun z => variation q l m z * ρ u.ψ.val z) μ)
    (i : Fin 3) : l * chart.d i m - m * chart.d i l = 0 := by
  have hr : One.Readout u q.A := ⟨fun p x => by
      simpa only [One.evalCap,q.value] using h p x,
    fun z p => by simpa using q.cs z p⟩
  exact parallel hx h hl hm ha hk (hs.order_zero hr (current_bound q l m) hi) i
#print axioms density_bound
#print axioms current_bound
#print axioms metric

end ADM.LapseShell.Dual
