import ADMLie

/-! # The shift generator is the cotangent lift of the Lie derivative

Vary all four fields directly in D[U]. Stokes' formula identifies the
momentum variations of its Hamiltonian vector field. This also computes
the bracket of two independent shifts.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R}

def lieJet (C : Chart R) (U : Vec R) (q : Tensor (Jet R)) : Tensor (Jet R) :=
  fun i j => ∑ k, ((U k,0) ⋆ jetD C k (q i j) +
    q k j ⋆ (C.d i (U k),0) + q i k ⋆ (C.d j (U k),0))

theorem lieJet_eq (U : Vec R) (q h : Tensor R) :
    lieJet C U (jetT q h) = jetT (lie C U q) (lie C U h) := by
  ext i j <;> simp only [lieJet, jetT, jetMul, jetD, Prod.fst_sum, Prod.snd_sum,
    Prod.fst_add, Prod.snd_add, lie, zero_mul, mul_zero, zero_add, add_zero]

namespace Metric
variable (g : Metric C) (z : State R) (L : Integral C) (U V : Vec R)

def shiftJet (h Y : Tensor R) (a r : R) : Jet R :=
  jetPair (jetT z.P Y) (lieJet C U (jetT g.q h)) +
    (z.ρ,r) ⋆ (∑ i, (U i,0) ⋆ jetD C i (z.φ,a))

theorem shift_expansion (h Y : Tensor R) (a r : R) :
    g.shiftJet z U h Y a r =
      (pair z.P (lie C U g.q) + z.ρ * C.dir U z.φ,
       pair Y (lie C U g.q) + pair z.P (lie C U h) + (r * C.dir U z.φ + z.ρ * C.dir U a)) := by
  rw [shiftJet, lieJet_eq, jetPair_eq]
  ext <;> simp only [jetMul, jetD, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
    Electric.Chart.dir, zero_mul, zero_add]

/-- The signs of the momentum rates follow from the canonical pairing.
The first-order formula is valid for arbitrary variations. -/
theorem shift_variation (h Y : Tensor R) (a r : R) :
    L.avg (g.shiftJet z U h Y a r).2 =
    L.avg (pair Y (lie C U g.q) + r * C.dir U z.φ -
       pair (momentumRate C U z.P) h - densityRate C U z.ρ * a) := by
  rw [shift_expansion]
  have hp := each_density C U L (pair z.P h)
  rw [← momentum_lie, map_add] at hp
  have ht := smear_density C U L z.ρ a
  rw [mul_comm a, mul_comm _ z.ρ] at ht
  simp only [map_add, map_sub]
  linarith

def shiftBracket : ℝ :=
  L.avg (g.shiftJet z U (lie C V g.q) (momentumRate C V z.P)
    (C.dir V z.φ) (densityRate C V z.ρ)).2

theorem shift_shift : g.shiftBracket z L U V = g.D z L (C.br U V) := by
  rw [shiftBracket, shift_expansion, D, ← lie_br, pair_sub, C.br_dir]
  have hp := each_density C V L (pair z.P (lie C U g.q))
  rw [← momentum_lie, map_add] at hp
  have ht := smear_density C V L z.ρ (C.dir U z.φ)
  rw [mul_comm (C.dir U z.φ), mul_comm _ z.ρ] at ht
  simp only [mul_sub, map_add, map_sub]
  linarith

end Metric
#print axioms Metric.shift_expansion
#print axioms Metric.shift_variation
#print axioms Metric.shift_shift
end ADM
