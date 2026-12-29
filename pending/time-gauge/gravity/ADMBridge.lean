import ADMBracket

/-!
# The first-order coefficient needed by a quantum kinetic operator

This classical identity is tested against arbitrary canonical momenta.
It fixes the term with one derivative in a commutator with a potential.
It does not prescribe a regulator or a quantum operator domain.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R}

def State.rest (z : State R) : State R :=
  { z with P := 0, sym := fun _ _ => rfl, ρ := 0 }

def minimal (Λ : ℝ) : Coupling := ⟨1/2,1,1,Λ⟩

namespace Metric
variable (g : Metric C) (z : State R) (Λ : ℝ) (L : Integral C) (N M : R)

/-- Evaluate the potential, including the scalar gradient, at zero momentum. -/
def potential : ℝ := g.H z.rest (minimal Λ) L N

/-- The symmetric kinetic tensor as a map from momenta to covariant
metric and scalar variations. This returns half the configuration rates. -/
def kineticMap (P : Tensor R) (ρ : R) : Tensor R × R :=
  ((N * g.w) • (both g.q P - (half R * pair g.q P) • g.q), N * half R * g.w * ρ)

/-- Terms not differentiating the perturbation. T has both indices raised. -/
def potentialLocal (T : Tensor R) (a : R) : R :=
  g.dv T * (2 * constR R Λ + z.V - g.ric) +
  g.v * (z.Vφ * a + pair T (ricci C g.G)) +
  half R * (g.dv T * g.normGrad z - g.v * pair T (outer (grad C z.φ) (grad C z.φ)))

/-- The functional of δq and δφ after one integration by parts.
It agrees with the direct derivative on symmetric variations. -/
def dPotential (h : Tensor R) (a : R) : ℝ :=
  let T := both g.b h
  L.avg (N * g.potentialLocal z Λ T a +
    dot (grad C N) (g.v • (g.divCov T - applyVec g.b (grad C (pair g.q T)))) +
    N * (g.v * dot (grad C a) (applyVec g.b (grad C z.φ))))

theorem potential_local (T : Tensor R) (a : R) :
    g.localPart z.rest (minimal Λ) T 0 a 0 = g.potentialLocal z Λ T a := by
  simp only [localPart, kinetic, dK, tau, potentialLocal, State.rest, minimal, zero_pair,
    pair_zero, normGrad, constR, map_one]
  ring

theorem dPotential_direct {h : Tensor R} (hs : Sym h) (a : R) :
    g.dPotential z Λ L N h a =
    L.avg (N * (g.energyJet z.rest (minimal Λ) (both g.b h) 0 a 0).2) := by
  rw [first_smeared, potential_local, current_change _ (both_sym _ hs)]
  simp only [dPotential, minimal, State.rest, constR, map_one, one_mul]

theorem dPotential_add (h k : Tensor R) (a b : R) :
    g.dPotential z Λ L N (h + k) (a + b) =
      g.dPotential z Λ L N h a + g.dPotential z Λ L N k b := by
  have gradAdd (x y : R) : grad C (x+y) = grad C x + grad C y :=
    funext fun i => map_add (C.d i) x y
  have cv (A B : Tensor R) : g.divCov (A+B) = g.divCov A + g.divCov B := by
    ext i
    simp only [divCov, cov, act_add, add_act, dT, Pi.add_apply, map_add, sum_add_distrib]
    abel
  have dt (A B X : Vec R) : dot (A+B) X = dot A X + dot B X := by
    rw [dot_comm, dot_add, dot_comm X, dot_comm X]
  have pt (A B X : Tensor R) : pair (A+B) X = pair A X + pair B X := by
    rw [pair_comm, pair_add, pair_comm X, pair_comm X]
  dsimp only [dPotential]
  rw [← map_add]
  congr 1
  simp only [both_add, potentialLocal, dv, pair_add, pt, gradAdd, cv, apply_add, dt,
    dot_mul, dot_sub, dot_add]
  ring

theorem dPotential_smul (r : ℝ) (h : Tensor R) (a : R) :
    g.dPotential z Λ L N (r • h) (r • a) = r * g.dPotential z Λ L N h a := by
  let u := constR R r
  have sm : r • h = u • h := by
    ext i j
    exact Algebra.smul_def r (h i j)
  have sm' : r • a = u * a := Algebra.smul_def r a
  have gradConst (x : R) : grad C (u*x) = u • grad C x := by
    rw [grad_mul, grad_const, smul_zero, add_zero]
  have cv (A : Tensor R) : g.divCov (u • A) = u • g.divCov A := by
    ext i
    simp only [divCov, cov_scale, u, d_const, zero_smul, add_zero, Pi.smul_apply,
      smul_eq_mul, mul_sum]
  have dt (A X : Vec R) : dot (u • A) X = u * dot A X := by
    rw [dot_comm, dot_mul, dot_comm]
  have pt (A X : Tensor R) : pair (u • A) X = u * pair A X := by
    rw [pair_comm, pair_mul, pair_comm]
  rw [sm, sm']
  dsimp only [dPotential]
  rw [← average_const]
  congr 1
  simp only [both_mul, potentialLocal, dv, pair_mul, pt, gradConst, cv, apply_mul, dt,
    dot_mul, dot_sub, u]
  ring

def potentialForm : (Tensor R × R) →ₗ[ℝ] ℝ where
  toFun x := g.dPotential z Λ L N x.1 x.2
  map_add' _ _ := g.dPotential_add z Λ L N _ _ _ _
  map_smul' _ _ := g.dPotential_smul z Λ L N _ _ _

theorem kinetic_pairing (P Q : Tensor R) (ρ σ : R) :
    pair P (g.kineticMap N Q σ).1 + ρ * (g.kineticMap N Q σ).2 =
    pair Q (g.kineticMap N P ρ).1 + σ * (g.kineticMap N P ρ).2 := by
  simp only [kineticMap, pair_mul, pair_sub]
  rw [pair_both g.q P Q g.sq, pair_comm g.q Q, pair_comm g.q P]
  ring

theorem kinetic_sym :
    Sym (g.kineticMap N z.P z.ρ).1 := by
  intro i j
  simp only [kineticMap, Pi.smul_apply, Pi.sub_apply, both_sym _ z.sym i j, g.sq i j]

theorem twice_kinetic :
    let p := minimal Λ
    let k := g.kineticMap N z.P z.ρ
    both g.b (k.1 + k.1) = N • g.velocity z p ∧ k.2 + k.2 = N * g.speed z p := by
  simp only [kineticMap, velocity, speed, minimal, tau, both_add, both_mul, both_sub,
    both_cancel _ _ g.inverse, show both g.b g.q = g.b by
      rw [both_act, sym_transpose g.sb, ← act_assoc, g.inverse, delta_act],
    constR, map_one]
  constructor
  · ext i j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, half]
    ring
  · linear_combination N * g.w * z.ρ * (two_half (R := R))

/-- The variation of the ultralocal kinetic part is proportional to M.
Its contraction with N therefore cancels in the opposite order. -/
theorem kinetic_cancellation (p : Coupling) :
    let F := g.velocity z p
    let a := g.speed z p
    let rest := fun m => (g.energyJet z.rest p (m • F) 0 (m*a) 0).2
    g.canonicalBracket z p L N M = L.avg (N * rest M) - L.avg (M * rest N) := by
  simp only [canonicalBracket, along, energy_expansion, first, local_scale, ← map_sub]
  congr 1
  simp only [State.rest]
  ring

theorem twice_potential :
    let k := g.kineticMap M z.P z.ρ
    2 * g.dPotential z Λ L N k.1 k.2 =
      L.avg (N * (g.energyJet z.rest (minimal Λ) (M • g.velocity z (minimal Λ))
        0 (M * g.speed z (minimal Λ)) 0).2) := by
  dsimp only
  have h := g.kinetic_sym z M
  have hs : Sym ((g.kineticMap M z.P z.ρ).1 + (g.kineticMap M z.P z.ρ).1) := by
    intro i j
    simp only [Pi.add_apply, h i j]
  rw [two_mul, ← dPotential_add, dPotential_direct _ _ _ _ _ hs,
    (g.twice_kinetic z Λ M).1, (g.twice_kinetic z Λ M).2]

/-- Tested against all symmetric tensor momenta and scalar momenta.
The shift follows from the potential and kinetic tensor. -/
theorem bridge :
    2 * (g.dPotential z Λ L N (g.kineticMap M z.P z.ρ).1 (g.kineticMap M z.P z.ρ).2 -
         g.dPotential z Λ L M (g.kineticMap N z.P z.ρ).1 (g.kineticMap N z.P z.ρ).2) =
      L.avg (pair z.P (lie C (g.metricShift N M) g.q) + z.ρ * C.dir (g.metricShift N M) z.φ) := by
  rw [mul_sub, twice_potential, twice_potential, ← kinetic_cancellation]
  exact g.einstein z _ L N M rfl (one_mul _)

end Metric
#print axioms Metric.dPotential_direct
#print axioms Metric.dPotential_add
#print axioms Metric.dPotential_smul
#print axioms Metric.kinetic_pairing
#print axioms Metric.kinetic_cancellation
#print axioms Metric.bridge
end ADM
