import GraphKinematicsFibre

/-! # Turning pointwise kinetic data into a volume sector

The auxiliary set Z may include every classical configuration, whether
or not it belongs to the support of the probability law on Ω. -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

open TorusSpace MeasureTheory LapseShell LapseShell.Torus LapseShell.Torus.Face
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {D Ω : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [MeasurableSpace Ω] {μ : Measure Ω} {s : Positions D (Lp ℂ 2 μ)}

structure Kinetic (D Z X : Type) [CommRing D] [Algebra ℂ D] [StarRing D] where
  g : Z → X → Metric Fibre.frozen
  ev : Z → D →ₗ[ℂ] ℂ
  separates : ∀ a b, (∀ z, ev z a = ev z b) → a=b
  gradient : Z → D → X → Symbol.Field ℂ
  smear : X → R →+* ℂ
  integrate : (X → ℂ) → ℂ
  scale : ∀ (u : ℂ) (f : X → ℂ), integrate (fun x => u*f x) = u * integrate f
  P : R → D
  Γ : R → Tensor D
  κ : ℝ
  nonzero : κ ≠ 0
  volume : ∀ z p, ev z (P p) = integrate (fun x => smear x p * (g z x).v)
  variation : ∀ z p x, gradient z (P p) x = Fibre.covector (g z x) (smear x p)
  pairing : ∀ z N a b, ev z ((Γ N).G a b) =
    (κ:ℂ)*integrate (fun x => Symbol.contract (gradient z b x)
      (Symbol.A (g z x) (smear x N) (gradient z a x)))

namespace Kinetic
variable {Z X : Type} (k : Kinetic D Z X)

theorem diagonal (N p l : R) :
    (k.Γ N).G (k.P p) (k.P l) = (((-3/8:ℝ)*k.κ:ℝ):ℂ) • k.P (N*(p*l)) := by
  apply k.separates
  intro z
  rw [k.pairing,map_smul,smul_eq_mul,k.volume]
  simp only [k.variation,Fibre.contact,map_mul]
  rw [k.scale]
  push_cast
  simp_rw [mul_comm (k.smear _ l) (k.smear _ p)]
  ring

theorem contracted {N M p l : R} (h : N*p=M*l) (b : D) :
    (k.Γ N).G (k.P p) b = (k.Γ M).G (k.P l) b := by
  apply k.separates
  intro z
  rw [k.pairing,k.pairing]
  congr 2
  funext x
  rw [k.variation,k.variation,Fibre.coincident _ (show k.smear x N*k.smear x p =
    k.smear x M*k.smear x l by rw [←map_mul,←map_mul,h])]

def sector (v : Ω → Volume) (W : R → s.Potential) (T : R → s.Operator)
    (ht : ∀ N, s.Develops (k.Γ N) (W N) (T N))
    (hr : ∀ p, star (k.P p) = k.P p) (hd : ∀ p, s.Total (k.P p))
    (hv : ∀ p b, ∀ᵐ z ∂μ, s.J (k.P p*b) z = ((v z).A p:ℂ)*s.J b z) :
    VolumeSector s where
  v := v
  P := k.P
  Γ := k.Γ
  W := W
  T := T
  κ := k.κ
  nonzero := k.nonzero
  develops := ht
  real := hr
  total := hd
  value := hv
  diagonal _ := k.diagonal _ _ _
  contracted _ _ := k.contracted

end Kinetic
#print axioms Kinetic.diagonal
#print axioms Kinetic.contracted
#print axioms Kinetic.sector
end ADM.GraphKinematics
