import LapsePairMass

/-! # Only three fixed normal outputs enter the angular estimate -/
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
theorem marks (h : One.Readout u A) (N : ℕ) :
    ∑ n ∈ range N, Band.M (P.probes u) n ≤ P.K * ‖u.ψ.val‖^2 :=
  mass P h _ _

theorem primary_load (h : One.Readout u A) (N : ℕ) :
    Band.loading P.turn (pulled P u) N P.turn.L ≤ P.K * ‖u.H l u.ψ‖^2 := by
  change ∑ n ∈ range (N+1),
    (‖u.F (P.C n) ((pulled P u).H 1 u.ψ)‖^2 +
    ‖u.F (P.S n) ((pulled P u).H 1 u.ψ)‖^2) ≤ _
  rw [primary]
  exact mass P h _ _

theorem secondary_load (h : One.Readout u A) (N : ℕ) :
    Band.loading P.turn (pulled P u) N (P.turn.M 0) ≤ P.K * ‖u.H m u.ψ‖^2 := by
  change ∑ n ∈ range (N+1),
    (‖u.F (P.C n) ((pulled P u).H P.b u.ψ)‖^2 +
    ‖u.F (P.S n) ((pulled P u).H P.b u.ψ)‖^2) ≤ _
  rw [secondary]
  exact mass P h _ _

theorem initial_energy (h : One.Readout u A) :
    Band.U (P.probes u) 0 = ‖u.hit l P.w‖^2 := by
  change ‖(pulled P u).hit 1 (co (rotor P.b) 0)‖^2 +
    ‖(pulled P u).hit 1 (si (rotor P.b) 0)‖^2 = _
  have e (p) : (pulled P u).hit 1 p = One.hitMap h l (P.w*p) := by
    rw [Study.hit,primary]; rfl
  rw [e,e,show co (rotor P.b) 0 = 1 from rfl,show si (rotor P.b) 0 = 0 from rfl,
    mul_one,mul_zero,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
  rfl

theorem add_velocity (h : One.Readout u A) (l : R) (p q : R) :
    u.velocity l (p+q) = u.velocity l p + u.velocity l q := by
  simp only [Study.velocity,Study.base,h.add,
    show u.hit l (p+q) = u.hit l p + u.hit l q from map_add (One.hitMap h l) _ _]
  abel
#print axioms marks
#print axioms primary_load
#print axioms secondary_load
#print axioms initial_energy
#print axioms add_velocity

end ADM.LapseShell.Dual
