import TorusOsgoodSymbolic
import TorusUnitaryEvolution

/-! # Actual neutral-sector propagator and the integrated balance estimate -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 720000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusUnitary (Path)
variable {F G K B R P : ℝ → Detector} {v : ℝ → ↥neutral}


theorem observable_continuous {O : Hamiltonian} (ho : Continuous O) (hv : Continuous v) :
    Continuous (observable v O) := by
  unfold observable expect
  exact Complex.continuous_re.comp (hv.inner (𝕜:=ℂ) (ho.clm_apply hv))

theorem Symbolic.estimate (e : Symbolic T h a b c K F G B R P)
    (hh : 0 < h) (hk : TimeContinuous K) (hv : Continuous v) :
    Estimate T h a (b+c*h) v (measureOp K) (measureOp F) (measureOp G)
      (measureOp B) (measureOp R) := by
  have hc : Continuous (velocity h (measureOp K) (measureOp B) (measureOp R)) :=
    e.rate.act.add (((hk.act.clm_comp e.test.act).sub (e.test.act.clm_comp hk.act)).const_smul _)
  refine ⟨(observable_continuous e.target.act hv).intervalIntegrable _ _,
    (observable_continuous hc hv).intervalIntegrable _ _, e.operator_deriv, ?_,
    fun t ht => Detector.distance (e.value_error t ht), e.velocity_error hh⟩
  intro t _
  exact ⟨‖measureOp B t‖ + 1,
    (e.test.act.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hs => le_of_lt hs⟩

/-- Fixed time-dependent Hamiltonian on the full neutral Hilbert space. -/
def TimeContinuous.path (u : TimeContinuous K) : Path ↥neutral where
  H := measureOp K
  continuous := u.act
  hermitian t := AntiWick.Infinite.physical_selfAdjoint (K t).value (K t).measurable
    (K t).bounded (K t).invariant

def evolved (u : Path ↥neutral) (h : ℝ) (x : ↥neutral) (t : ℝ) :=
  u.evolve h⁻¹ 0 t x

theorem evolved_start (u : Path ↥neutral) (h : ℝ) (x : ↥neutral) :
    evolved u h x 0 = x := u.evolve_self _ _ _

theorem evolved_continuous (u : Path ↥neutral) (h : ℝ) (x : ↥neutral) :
    Continuous (evolved u h x) :=
  continuous_iff_continuousAt.mpr fun t => (u.evolve_derivative h⁻¹ 0 t x).continuousAt

theorem evolved_solves (u : Path ↥neutral) (hh : 0 < h) {x : ↥neutral} (hx : ‖x‖ ≤ 1) :
    Schrodinger T h u.H (evolved u h x) := by
  refine ⟨hh, by rw [evolved_start]; exact hx, fun t _ => u.hermitian t, ?_⟩
  intro t _
  simpa only [evolved,Complex.ofReal_inv,div_eq_mul_inv] using u.evolve_derivative h⁻¹ 0 t x

theorem Symbolic.balance (e : Symbolic T h a b c K F G B R P)
    (hh : 0 < h) (hk : TimeContinuous K) {x : ↥neutral} (hx : ‖x‖ ≤ 1) :
    Balance T (2*a + (b+c*h)*T)
      (observable (evolved hk.path h x) (measureOp F))
      (observable (evolved hk.path h x) (measureOp G)) :=
  operator_balance (evolved_solves hk.path hh hx)
    (e.estimate hh hk (evolved_continuous _ _ _))

#print axioms Symbolic.estimate
#print axioms evolved_solves
#print axioms Symbolic.balance
end ADM.Quantum.Osgood
