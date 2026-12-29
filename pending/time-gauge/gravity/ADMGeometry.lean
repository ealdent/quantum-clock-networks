import ADMLevi
import ADMTorus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Arbitrary smooth periodic metrics

The preceding bracket uses algebraic geometric data. Here they are
constructed from a single symmetric matrix of arbitrary smooth functions,
with positive determinant everywhere. This includes all positive definite
spatial metrics on the smooth three-torus. No inverse, connection,
volume, or parallel-transport identities are left to the caller.
-/
noncomputable section
namespace ADM.Torus
open TorusSpace
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

def PositiveDet (q : Tensor R) : Prop := ∀ x, 0 < eval x (det q)

def volume (q : Tensor R) (hp : PositiveDet q) : R :=
  ⟨fun x => Real.sqrt (eval x (det q)), (smooth (det q)).sqrt (fun x => (hp x).ne'),
    fun i x => congrArg Real.sqrt (periodic (det q) i x)⟩

theorem volume_positive (q : Tensor R) (hp : PositiveDet q) (x : Point) :
    0 < eval x (volume q hp) := Real.sqrt_pos.2 (hp x)

theorem volume_sq (q : Tensor R) (hp : PositiveDet q) : volume q hp * volume q hp = det q := by
  apply eval_ext
  intro x
  rw [map_mul, ← pow_two]
  exact Real.sq_sqrt (hp x).le

def geometry (q : Tensor R) (hs : Sym q) (hp : PositiveDet q) : Metric chart :=
  fromMetric chart q (volume q hp) (reciprocal _ (fun x => (volume_positive q hp x).ne'))
    hs (volume_sq q hp) (mul_reciprocal _ _)

theorem geometry_spec (q : Tensor R) (hs : Sym q) (hp : PositiveDet q) :
    let g := geometry q hs hp
    g.q = q ∧ g.v * g.v = det q ∧ (∀ x, 0 < eval x g.v) ∧ g.G = levi chart q g.b :=
  ⟨rfl, volume_sq q hp, volume_positive q hp, rfl⟩

theorem volume_jet (q : Tensor R) (hs : Sym q) (hp : PositiveDet q) (T : Tensor R) :
    let g := geometry q hs hp
    (g.v, g.dv T) ⋆ (g.v, g.dv T) = detJet (jetT q (both q T)) :=
  volume_derivative (C := chart) hs (volume_sq q hp)
    (mul_reciprocal _ (fun x => (volume_positive q hp x).ne')) T

/-- The off-shell equality now takes the raw metric and matter data
on the torus as inputs. The cosmological term and the scalar potential
remain arbitrary. -/
theorem normal_bracket (q : Tensor R) (hs : Sym q) (hp : PositiveDet q)
    (z : State R) (Λ : ℝ) (N M : R) :
    let g := geometry q hs hp
    g.canonicalBracket z ⟨1/2,1,1,Λ⟩ cell N M = g.D z cell (g.metricShift N M) :=
  (geometry q hs hp).einstein z _ cell N M rfl (one_mul _)

#print axioms geometry_spec
#print axioms volume_jet
#print axioms normal_bracket
end ADM.Torus
