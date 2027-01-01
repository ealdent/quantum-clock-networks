import TorusStaticResponse
import LatticeChartSecond

/-! # Removable divided differences of the exact complement with every spatial derivative -/
noncomputable section
namespace ADM.Quantum.Osgood.Static
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeChart (Complement Mcost scalarEq vectorEq shifted)
open LatticeAtlas (Free)
open TorusModuli (Hom uniform)
open TorusAtlas (Atlas Ball Coord frame frame_free line)
open TorusAtlas.Clip (Window domain domain_iff)
open EinsteinKinetic (MatJet)
open Real (exp)
variable {s c a r : ℝ} {u : Atlas s c} {e : Hom} {x p : Coord}

open LatticeChart (matrix_jets slopeT)

def normalizedP (u : Atlas s c) (r : ℝ) (e : Hom) (x p : Coord) :=
  slopeT (shiftedP u r e x p) (response u r e x p)

theorem coefficient_zero (u : Atlas s c) (r : ℝ) (e : Hom) (x p : Coord) :
    normalizedP u r e x p 0 = response u r e x p := by
  funext i j
  rw [normalizedP,slopeT,secant_zero]

variable (hd : Ball s u.t (staticState r e)) (x p : Coord)
include hd

theorem regular (i j : I) : SmoothNear (fun t => shiftedP u r e x p t i j) := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp (TorusAtlas.line_inside u hd x p)
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have hr := he (show dist y.1 (0:ℝ) < δ by simpa [Real.dist_eq] using hy)
  have hm : ContDiff ℝ ∞ (fun z : ℝ × Point => (path r e x p z.1,z.2)) := by
    unfold path line
    fun_prop
  exact (((u.analytic_P hr y.2 i j).contDiffAt).comp y hm.contDiffAt).contDiffWithinAt

theorem second : ∃ B, MatJet (normalizedP u r e x p) B := by
  obtain ⟨A,B,hA,hB⟩ := matrix_jets (P:=shiftedP u r e x p) (regular hd x p)
  have he : response u r e x p = A := by
    funext i j
    apply eval_ext
    intro y
    exact ((response_jet hd x p i j).base.pointwise y).unique ((hA i j).base.pointwise y)
  exact ⟨B,by rw [normalizedP,he]; exact hB⟩

theorem factor (t : ℝ) : shiftedP u r e x p t = t • normalizedP u r e x p t := by
  by_cases ht : t = 0
  · rw [ht,initial hd,zero_smul]
  funext i j
  rw [Pi.smul_apply,Pi.smul_apply,normalizedP,slopeT,secant,if_neg ht,initial hd,
    Pi.zero_apply,Pi.zero_apply,sub_zero,smul_smul,mul_inv_cancel₀ ht,one_smul]

#print axioms coefficient_zero
#print axioms second
#print axioms factor

end ADM.Quantum.Osgood.Static
