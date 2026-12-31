import LapsePairLoad

/-! # The measured contact is constant through the angular family -/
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
variable {d : Cap.Density Ω} {κ : ℝ}
/-- A single weak double commutator at the chosen state. Its two
legs use the same reading. This needs no second normal action. -/
def Contact (u : Study R (Torus.State μ F)) (d : Cap.Density Ω) (l : R) (κ : ℝ) :=
  ∀ p, u.mixed l p ⟨u.F p u.ψ.val,u.keeps p⟩ =
    3/4 * κ * Cap.exposure d u.ψ.val (l*p*p)

theorem mixed (h : One.Readout u A) (l p : R) :
    u.mixed l p ⟨u.F p u.ψ.val,u.keeps p⟩ =
      -2 * realPair (u.velocity l p) (u.F p u.ψ.val) := by
  let x := u.F p u.ψ.val
  change realPair (u.H l u.ψ) (u.F p x) - realPair x (u.hit l p) -
    realPair x (u.hit l p) + realPair (u.F p x) (u.H l u.ψ) = _
  rw [flip (u.F p x),flip x (u.hit l p),
    ← One.row_move (h.action p x) (h.action p (u.H l u.ψ))]
  simp only [Study.velocity,Study.base,realPair,inner_sub_left,Complex.sub_re,x]
  ring

def strength (d : Cap.Density Ω) (x : Torus.State μ F) (κ : ℝ) :=
  |(-3/8)*κ * Cap.exposure d x (l*P.w*P.w)|

theorem signal (h : One.Readout u A) (hc : Contact u d l κ) (n : ℕ) :
    Band.signal (P.probes u) n = strength P d u.ψ.val κ := by
  have hm (p : R) : realPair (u.velocity l p) (u.F p u.ψ.val) =
      (-3/8)*κ*Cap.exposure d u.ψ.val (l*p*p) := by
    have hh := hc p
    rw [mixed h] at hh
    linarith only [hh]
  have he : l*P.C n*P.C n + l*P.S n*P.S n = l*P.w*P.w := by
    simpa only [mul_add,← mul_assoc] using congrArg (l * ·) (P.squares n)
  rw [P.signal,hm,hm,← mul_add,← map_add,he,strength]
#print axioms mixed
#print axioms signal

end ADM.LapseShell.Dual
