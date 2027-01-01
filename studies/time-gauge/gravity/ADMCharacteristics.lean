import ADMMixed

/-!
# The scalar characteristic coefficient from Hamilton's equations

For unit lapse and zero shift the scalar acceleration has a unique
second-spatial-derivative term. We compute it from both momentum and
configuration derivatives, allowing the geometry itself to move.
-/
noncomputable section
namespace ADM.Metric
open Finset
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R}
variable (g : Metric C) (z : State R) (p : Coupling)

/-- Tensor density multiplying the spatial scalar gradient. -/
def conductivity : Tensor R := (constR R p.B * g.v) • g.b

def rhoRate (N : R) : R :=
  C.div (N • applyVec (g.conductivity p) (grad C z.φ)) - N * g.v * z.Vφ

theorem scalar_local (a r : R) :
    (g.energyJet z p 0 0 a r).2 =
      g.v * z.Vφ * a + r * g.speed z p +
      dot (grad C a) (applyVec (g.conductivity p) (grad C z.φ)) := by
  have b0 : both g.q 0 = 0 := by rw [both_act, zero_act, act_zero]
  have r0 : ricciChange C g.G 0 = 0 := by
    ext i j
    simp [ricciChange, component, dT, jac, slice, trace, diag, act]
  rw [energy_expansion]
  simp only [first, localPart, dK, dw, dv, speed, g.change_zero, r0, pair_zero, zero_pair,
    b0, lowered_zero, conductivity, scale_apply, dot_mul]
  linear_combination (constR R p.A * g.w * z.ρ * r) * (two_half (R := R))

/-- The two scalar Hamilton equations tested against arbitrary scalar
and momentum variations. The flux divergence follows by Stokes. -/
theorem scalar_equations (L : Integral C) (N a r : R) :
    L.avg (N * (g.energyJet z p 0 0 a r).2) =
      L.avg (r * (N * g.speed z p) - a * g.rhoRate z p N) := by
  let X := N • applyVec (g.conductivity p) (grad C z.φ)
  have h : dot (grad C a) X + a * C.div X = C.div (a • X) := by
    rw [Electric.Chart.div_mul C X a, add_comm, dot_comm]
    rfl
  rw [scalar_local]
  have e :
      N * (g.v * z.Vφ * a + r * g.speed z p +
        dot (grad C a) (applyVec (g.conductivity p) (grad C z.φ))) =
      r * (N * g.speed z p) - a * g.rhoRate z p N + C.div (a • X) := by
    rw [← h, rhoRate]
    unfold X
    rw [dot_mul]
    ring
  rw [e, map_add, total_derivative, add_zero]

/-- Normal change of φ̇=Aρ/v at unit lapse. The change of the volume
is included through the metric velocity of the same Hamiltonian. -/
def acceleration : R :=
  constR R p.A * (g.dw (g.velocity z p) * z.ρ + g.w * g.rhoRate z p 1)

/-- At most one spatial derivative of φ appears here. -/
def lowerOrder : R :=
  constR R p.A * (g.dw (g.velocity z p) * z.ρ +
    g.w * (dot (divT C (g.conductivity p)) (grad C z.φ) - g.v * z.Vφ))

theorem principal :
    g.acceleration z p =
    constR R (p.A * p.B) * pair g.b (jac C (grad C z.φ)) + g.lowerOrder z p := by
  rw [acceleration, lowerOrder, rhoRate, one_smul, one_mul, div_apply, conductivity, scale_pair]
  simp only [constR, map_mul]
  linear_combination algebraMap ℝ R p.A * algebraMap ℝ R p.B *
    pair g.b (jac C (grad C z.φ)) * g.volume

theorem unit_cone (h : p.A * p.B = 1) :
    g.acceleration z p = pair g.b (jac C (grad C z.φ)) + g.lowerOrder z p := by
  rw [principal, h, constR, map_one, one_mul]

#print axioms scalar_equations
#print axioms principal
#print axioms unit_cone
end ADM.Metric
