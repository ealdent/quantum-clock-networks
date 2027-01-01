import NormalAct

/-! # Extracting a scalar acceleration from four configuration observables and one ordinary lapse -/
noncomputable section
namespace ADM.Quantum.NormalField
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- V, L, T, W integrate v, v², tr(q), 1/v over the coordinate torus. -/
structure Probes (D : Type*) [AddCommGroup D] [Module ℂ D] where
  H : Op D
  V : Op D
  L : Op D
  T : Op D
  W : Op D

namespace Probes

variable (p : Probes D)

def flux (F : Op D) := move p.H F

/-- Its scalar velocity has constant coefficient. -/
def clock := (2/3:ℂ) • move (p.flux p.L) p.H

def derivative (Q : Op D) := move p.clock Q

/-- The two commutators with the volume flux kill the matter potential. -/
def spatial := move (p.flux p.V) (move (p.flux p.V) p.clock + (3/2:ℂ) • p.clock)

/-- The remaining metric factors are removed by the trace, v² and reciprocal fluxes. -/
def flatGradient := (4/3:ℂ) • move (p.flux p.W)
    (move (p.flux p.L) (move (p.flux p.T) p.spatial))

/-- This observable is fixed before the mode is selected. -/
def squeeze := move p.clock p.flatGradient

structure Realized (J : D →ₗ[ℂ] E) : Prop where
  H : Sym J p.H
  V : Sym J p.V
  L : Sym J p.L
  T : Sym J p.T
  W : Sym J p.W

theorem clock_sym {J : D →ₗ[ℂ] E} (r : p.Realized J) : Sym J p.clock :=
  ((r.H.move r.L).move r.H).scale _ (by simp only [map_div₀,map_ofNat])

theorem spatial_sym {J : D →ₗ[ℂ] E} (r : p.Realized J) : Sym J p.spatial :=
  (r.H.move r.V).move (((r.H.move r.V).move (p.clock_sym r)).add
    ((p.clock_sym r).scale _ (by simp only [map_div₀,map_ofNat])))

theorem flatGradient_sym {J : D →ₗ[ℂ] E} (r : p.Realized J) : Sym J p.flatGradient :=
  ((r.H.move r.W).move ((r.H.move r.L).move ((r.H.move r.T).move
    (p.spatial_sym r)))).scale _ (by simp only [map_div₀,map_ofNat])

theorem squeeze_sym {J : D →ₗ[ℂ] E} (r : p.Realized J) : Sym J p.squeeze :=
  (p.clock_sym r).move (p.flatGradient_sym r)

/-- Mixed principal symbol and commutativity with the scalar force. -/
structure MetricSlot (Q F : Op D) : Prop where
  zero : move (p.flux F) Q = 0
  independent : move (p.flux F) (p.derivative Q) = 0

/-- Auxiliary multiplication operators required on one Fourier mode.
Z, U are the gradient and interaction terms in the force.
Z₂, U₂ replace v by v². Y₁, Y₂ use the coordinate identity matrix. -/
structure Coeff (D : Type*) [AddCommGroup D] [Module ℂ D] where
  Z : Op D
  U : Op D
  Z₂ : Op D
  U₂ : Op D
  Y₁ : Op D
  Y₂ : Op D

structure Laws (Q : Op D) (c : Coeff D) (κ : ℝ) : Prop where
  V : p.MetricSlot Q p.V
  L : p.MetricSlot Q p.L
  T : p.MetricSlot Q p.T
  W : p.MetricSlot Q p.W
  force : move p.H (p.derivative Q) = (-1:ℂ) • (c.Z + c.U)
  first : move (p.flux p.L) c.Z = (-(1/2):ℂ) • c.Z₂
  second : move (p.flux p.L) c.U = (-(3/2):ℂ) • c.U₂
  gradient : move (p.flux p.V) c.Z₂ = (-1:ℂ) • c.Z₂
  interaction : move (p.flux p.V) c.U₂ = (-(3/2):ℂ) • c.U₂
  erase : move (p.flux p.T) c.Z₂ = (-2:ℂ) • c.Y₁
  raise : move (p.flux p.L) c.Y₁ = (-(3/2):ℂ) • c.Y₂
  scalar : move (p.flux p.W) c.Y₂ = ((3/2:ℂ) * κ) • Q

variable {p} {Q : Op D} {c : Coeff D} {κ : ℝ} (h : p.Laws Q c κ)
include h

theorem Laws.response : move p.clock (p.derivative Q) = (1/3:ℂ) • c.Z₂ + c.U₂ := by
  rw [clock,smul_move,through h.L.independent,h.force,move_smul,move_add,h.first,h.second]
  module

theorem Laws.spatial_zero : move p.spatial Q = 0 := by
  rw [spatial,through h.V.zero,add_move,through h.V.zero,smul_move,
    ← derivative,h.V.independent,move_add,move_zero,move_smul,h.V.independent,
    smul_zero,add_zero]

theorem Laws.spatial_response : move p.spatial (p.derivative Q) =
    (-(1/6):ℂ) • c.Z₂ := by
  rw [spatial,through h.V.independent,add_move,through h.V.independent,smul_move,
    h.response]
  simp only [move_add,move_smul,h.gradient,h.interaction]
  module

theorem Laws.flat_zero : move p.flatGradient Q = 0 := by
  rw [flatGradient,smul_move,through h.W.zero,through h.L.zero,through h.T.zero,
    h.spatial_zero,move_zero,move_zero,move_zero,smul_zero]

theorem Laws.flat_force : move p.flatGradient (p.derivative Q) = -(κ:ℂ) • Q := by
  rw [flatGradient,smul_move,through h.W.independent,through h.L.independent,
    through h.T.independent,h.spatial_response,move_smul,h.erase]
  simp only [move_smul,h.raise,h.scalar]
  module

theorem Laws.heat : move p.squeeze Q = (κ:ℂ) • Q := by
  rw [squeeze,move_move,h.flat_zero,move_zero,← derivative,h.flat_force,
    neg_smul,zero_sub,neg_neg]

end Probes

#print axioms Probes.clock_sym
#print axioms Probes.spatial_sym
#print axioms Probes.flatGradient_sym
#print axioms Probes.squeeze_sym
#print axioms Probes.Laws.response
#print axioms Probes.Laws.spatial_zero
#print axioms Probes.Laws.spatial_response
#print axioms Probes.Laws.flat_zero
#print axioms Probes.Laws.flat_force
#print axioms Probes.Laws.heat
end ADM.Quantum.NormalField
