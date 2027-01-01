import LatticeChartConstraints
import LatticeChartFlowNoether

/-! # Exact equivariance on every overlap of the input box -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

theorem extend_orbit (v : Point) (x : Coord S) :
    extend (orbit v x) = LatticeCharge.rotate v (extend x) := by
  funext i
  by_cases h : (i.1,i.2.1) ∈ S
  · exact extend_at _ _ h _
  · simp [extend,LatticeCharge.rotate,h]

theorem field_orbit (v : Point) (x : Coord S) : field (orbit v x) = shifted v (field x) := by
  rw [field,extend_orbit]
  funext i j
  exact (LatticeCharge.synth_translated v S (extend x) (some (i,j))).symm

theorem shifted_delta (v : Point) : shifted v delta = delta := by
  funext i j
  change translate v (if i=j then 1 else 0) = if i=j then 1 else 0
  split <;> rfl

theorem shifted_scale (v : Point) (a : ℝ) (A : Tensor R) :
    shifted v (a • A) = a • shifted v A := by
  funext i j
  exact translate_smul v a _

theorem Chart.orbit_Z (v : Point) (hd : Inside s u.t d) (he : Inside s u.t (action v d)) :
    u.Z (action v d) = shifted v (u.Z d) := by
  apply u.regular.aligned.eqv
  constructor
  · change (g (u.core (action v d))).q = shifted v (g (u.core d)).q
    rw [u.metric he,u.metric hd,shifted_add,shifted_delta,← field_orbit]
    rfl
  · constructor
    · rw [boxD,he.amount,hd.amount]; rfl
    · rw [boxP,he.prepare,hd.prepare,shifted_scale,← field_orbit]; rfl

theorem Chart.orbit_P (v : Point) (hd : Inside s u.t d) (he : Inside s u.t (action v d)) :
    u.P (action v d) = shifted v (u.P d) := by
  rw [Chart.P,Chart.P,u.orbit_Z v hd he,shifted_add,shifted_scale,← field_orbit]
  rfl

theorem avg_pair_shift (v : Point) (X Y : Tensor R) :
    avg (pair (shifted v X) (shifted v Y)) = avg (pair X Y) := by
  simp only [pair,shifted,map_sum,← translate_mul,avg_translate]

theorem avg_diag_shift (v : Point) (X : Tensor R) : avg (diag (shifted v X)) = avg (diag X) := by
  simp only [diag,shifted,map_sum,avg_translate]

theorem orbit_coordinates (v : Point) (x y : Coord S) :
    coordinates S (extend (orbit v x)) (extend (orbit v y)) =
    coordinates S (extend x) (extend y) := by
  rw [← coordinate_pair,← coordinate_pair,← field,← field,← field,← field,field_orbit,
    field_orbit,avg_pair_shift]

theorem Chart.invariant_on (v : Point) (hd : Inside s u.t d) (he : Inside s u.t (action v d)) :
    u.H (action v d) = u.H d := by
  rw [Chart.H,Chart.H,ham,ham,u.orbit_Z v hd he,avg_diag_shift]
  simp only [action,orbit_coordinates]

theorem Chart.invariant :
    ∀ᶠ d in 𝓝 ((s,0,0) : Input S), ∀ᶠ v in 𝓝 (0:Point), u.H (action v d) = u.H d :=
  invariant_germ_of_neighborhood (U := {d | Inside s u.t d}) u.near
    (fun _ h v e => u.invariant_on v h e)

#print axioms Chart.orbit_Z
#print axioms Chart.invariant
end ADM.Quantum.LatticeChart
