import TorusOsgoodClip

/-! # Exact match of the clock generator and the two-time unitary propagator -/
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
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

variable (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)

theorem clock_act (t : ℝ) :
    (clockK frame ρ w t).act = ((-4/c:ℝ):ℂ) • (continuum frame ρ w).H (s+t) :=
  Detector.scale_act _ _

theorem clock_flow (p : TimeContinuous (clockK frame ρ w)) (t : ℝ) :
    p.path.evolve frame.hbar⁻¹ 0 t =
      (continuum frame ρ w).evolve (rate frame c) s (s+t) := by
  apply LinearIsometryEquiv.ext
  intro x
  let A := continuum frame ρ w
  let y (r : ℝ) := A.evolve (rate frame c) s (s+r) x
  have hsol : p.path.Solves frame.hbar⁻¹ univ y := by
    intro r _
    have hd := (A.evolve_derivative (rate frame c) s (s+r) x).scomp r
      ((hasDerivAt_id' r).const_add s)
    rw [one_smul] at hd
    apply hd.congr_deriv
    rw [TorusUnitary.Path.generator_apply]
    change (-Complex.I * (rate frame c:ℂ)) • A.H (s+r) (y r) =
      (-Complex.I * ((frame.hbar⁻¹:ℝ):ℂ)) • (clockK frame ρ w r).act (y r)
    rw [clock_act,ContinuousLinearMap.smul_apply,smul_smul]
    unfold TorusAtlas.Clip.rate
    rw [Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv]
    congr 1
    ring
  have hh := (p.path.solves_iff frame.hbar⁻¹ 0).mp hsol t
  have hy : y 0 = x := by
    dsimp [y]
    rw [add_zero,TorusUnitary.Path.evolve_self]
  rwa [hy] at hh

theorem clockPart_formula (S : Finset Site) {t : ℝ} (ht : |t| ≤ a) (z : AllMode → ℂ) :
    (clockPart frame ρ w S t).value z =
      (-4/c) * u.finiteH S (TorusAtlas.Clip.restrict a
        (TorusQuantum.decode frame ρ S (s+t,z ∘ embed S))) := by
  change (-4/c) * TorusAtlas.Clip.part frame ρ w S frame.unit (time s a (s+t)) z = _
  rw [TorusAtlas.Clip.time_eq (show |s+t-s| ≤ a by simpa only [add_sub_cancel_left]),
    TorusAtlas.Clip.section_formula]

#print axioms clock_act
#print axioms clock_flow
#print axioms clockPart_formula
end ADM.Quantum.Osgood
