import ADMHamiltonian

/-!
# The canonical configuration velocities and bracket

Since no momentum derivative occurs, the two normal generators can
be paired by differentiating each in the configuration direction
supplied by the other's momentum derivative. The latter is checked
for all momentum perturbations against the original density.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R}

namespace Metric
variable (g : Metric C) (z : State R) (p : Coupling)

def velocity : Tensor R := (2 * g.w) • (z.P - (constR R p.lam * g.tau z) • g.b)
def speed : R := constR R p.A * g.w * z.ρ

theorem velocity_sym : Sym (g.velocity z p) := by
  intro i j
  simp only [velocity, Pi.smul_apply, Pi.sub_apply, z.sym i j, g.sb i j]

theorem change_zero : g.change 0 = 0 := by
  ext i j k
  simp [change, changeLow, lowered, both, cov, dT, zero_act, act_zero]

theorem first_momentum (D : Tensor R) (r : R) :
    g.first z p 0 D 0 r = pair D (both g.q (g.velocity z p)) + r * g.speed z p := by
  have b0 : both g.q 0 = 0 := by rw [both_act, zero_act, act_zero]
  have r0 : ricciChange C g.G 0 = 0 := by
    ext i j
    simp [ricciChange, component, dT, jac, slice, trace, diag, act]
  have y : grad C 0 = 0 := funext fun _ => map_zero _
  have d0 (X : Vec R) : dot 0 X = 0 := by simp [dot]
  simp only [first, localPart, dK, dw, dv, velocity, speed, g.change_zero, r0, pair_zero,
    zero_pair, b0, lowered_zero, y, d0, both_mul, both_sub, g.lower_inverse, pair_mul,
    pair_sub, pair_both g.q z.P D g.sq, pair_comm g.q D]
  linear_combination (constR R p.A * g.w * z.ρ * r) * (two_half (R := R))

/-- The exact derivative of the smeared density with respect to its
two momenta. The metric velocity has both indices lowered here. -/
theorem momentum_variation (L : Integral C) (M : R) (D : Tensor R) (r : R) :
    L.avg (M * (g.energyJet z p 0 D 0 r).2) =
      L.avg (pair D (both g.q (M • g.velocity z p)) + r * (M * g.speed z p)) := by
  rw [energy_expansion]
  simp only [first_momentum, both_mul, pair_mul]
  congr 1
  ring

/-- Every term containing undifferentiated configuration variations
is proportional to the lapse multiplying that variation. -/
theorem local_scale (T : Tensor R) (a M : R) :
    g.localPart z p (M • T) 0 (M * a) 0 = M * g.localPart z p T 0 a 0 := by
  have e (B A : Tensor R) : pair (M • B) A = M * pair B A := by
    rw [pair_comm, pair_mul, pair_comm]
  simp only [localPart, dK, dv, dw, both_mul, pair_mul, e, lowered_scale, pair_zero, zero_pair]
  ring

/-- Direction supplied by the momentum derivative of H[M]. -/
def along (M : R) : R :=
  (g.energyJet z p (M • g.velocity z p) 0 (M * g.speed z p) 0).2

def canonicalBracket (L : Integral C) (N M : R) : ℝ :=
  L.avg (N * g.along z p M - M * g.along z p N)

/-- In the configuration variation we may first move the Ricci
divergence onto the lapse. -/
theorem first_smeared (L : Integral C) (N : R) (T : Tensor R) (a : R) :
    L.avg (N * (g.energyJet z p T 0 a 0).2) =
    L.avg (N * g.localPart z p T 0 a 0 +
      dot (grad C N) (g.current (g.change T)) +
      N * (constR R p.B * g.v * dot (grad C a) (applyVec g.b (grad C z.φ)))) := by
  rw [energy_expansion]
  simp only [first, mul_add, mul_sub, map_add, map_sub, g.palatini_smeared, sub_neg_eq_add]

theorem current_scale {T : Tensor R} (ht : Sym T) (M : R) :
    g.current (g.change (M • T)) =
      M • g.current (g.change T) +
      g.v • (applyVec T (grad C M) - pair g.q T • applyVec g.b (grad C M)) := by
  have hm : Sym (M • T) := fun i j => congrArg (M * ·) (ht i j)
  rw [g.current_change hm, g.current_change ht, div_cov_scale _ ht, pair_mul, grad_mul,
    apply_add, apply_mul, apply_mul]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The two lapse-gradient products cancel exactly because both the
inverse metric and the gravitational velocity are symmetric. -/
theorem current_skew {T : Tensor R} (ht : Sym T) (N M : R) :
    dot (grad C N) (g.current (g.change (M • T))) -
    dot (grad C M) (g.current (g.change (N • T))) =
      -dot (N • grad C M - M • grad C N) (g.current (g.change T)) := by
  rw [g.current_scale ht, g.current_scale ht, dot_comm (_ - _)]
  simp only [dot_add, dot_mul, dot_sub, dot_sym ht (grad C N) (grad C M),
    dot_sym g.sb (grad C N) (grad C M)]
  rw [dot_comm _ (g.current _), dot_comm (grad C M) (g.current _)]
  ring

theorem scalar_skew (N M : R) :
    N * (constR R p.B * g.v * dot (grad C (M * g.speed z p)) (applyVec g.b (grad C z.φ))) -
    M * (constR R p.B * g.v * dot (grad C (N * g.speed z p)) (applyVec g.b (grad C z.φ))) =
    constR R (p.A * p.B) * z.ρ * dot (N • grad C M - M • grad C N) (applyVec g.b (grad C z.φ)) := by
  rw [dot_comm, dot_comm (grad C (_ * _)), dot_comm (_ - _)]
  simp only [grad_mul, dot_add, dot_mul, dot_sub, speed, constR, map_mul]
  linear_combination (algebraMap ℝ R p.A * algebraMap ℝ R p.B * z.ρ *
    (N * dot (applyVec g.b (grad C z.φ)) (grad C M) -
     M * dot (applyVec g.b (grad C z.φ)) (grad C N))) * g.volume

def wedge (C : Chart R) (N M : R) : Vec R := N • grad C M - M • grad C N

/-- The surviving gravitational current and scalar flux obtained
directly from the canonical bracket, before interpreting the shift. -/
theorem bracket_current (L : Integral C) (N M : R) :
    g.canonicalBracket z p L N M =
    L.avg (-dot (wedge C N M) (g.current (g.change (g.velocity z p))) +
      constR R (p.A * p.B) * z.ρ * dot (wedge C N M) (applyVec g.b (grad C z.φ))) := by
  unfold canonicalBracket along wedge
  rw [map_sub, first_smeared, first_smeared, ← map_sub, local_scale, local_scale]
  congr 1
  linear_combination g.current_skew (g.velocity_sym z p) N M + g.scalar_skew z p N M

end Metric
#print axioms Metric.momentum_variation
#print axioms Metric.local_scale
#print axioms Metric.current_skew
#print axioms Metric.scalar_skew
#print axioms Metric.bracket_current
end ADM
