import LatticeChartLinearize

/-! # The tangent of the corrected momentum has no longitudinal or trace part -/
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
open scoped ContDiff
open Contact
open ShapeTime (joint)
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {s c r : ℝ} (u : Chart S s c)


theorem Chart.test_ray (r : ℝ) (x p : Coord S) {B : Tensor R} (bs : Sym B)
    (bt : pair delta B = 0) (bd : divT chart B = 0) (t : ℝ) :
    avg (pair B (u.P (ray r x p t))) = t * avg (pair B (dual r (field p))) := by
  rw [u.ray_P,pair_add,pair_rate,map_add,map_smul,smul_eq_mul,(u.complement _).cut B bs bt bd,
    add_zero]

theorem Chart.ray_tangent (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S)
    {T : Tensor R} (hT : MatJet (fun t => u.P (ray r x p t)) T) :
    T = dual r (field p) := by
  have h0 : u.P (ray r x p 0) = 0 := by rw [ray_zero,u.zero_P h]
  have hs := first_sym hT (fun _ => u.sym _)
  have ht := first_trace (field_trig x) hT h0 ((2/c)*Real.exp (-r)) (by
    filter_upwards [h.ray x p,u.ray_core h x p] with t ht he
    rw [← he]
    exact u.scalar ht)
  have hd := first_div (field_trig x) hT h0 hs
    (fun j => Real.exp (-(2*r))*moment (r,x,p) j) (u.ray_flux h x p)
  let k := dual r (field p)
  have hk : Transverse k := (field_trig p).scale _
  let B := T - k
  have bs : Sym B := fun i j => congrArg₂ (· - ·) (hs i j) (hk.sym i j)
  have bt : pair delta B = 0 := by rw [show B = T-k from rfl,pair_sub,ht,hk.trace,sub_zero]
  have bd : divT chart B = 0 := by
    funext j
    change (∑ i, chart.d i (T i j - k i j)) = 0
    simp only [map_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun (hd.trans hk.div.symm) j)
  have hd' := (pair_jet (MatJet.const B) hT).base.average
  rw [zero_pair,zero_add] at hd'
  have hK : HasDerivAt (fun t => avg (pair B (u.P (ray r x p t)))) (avg (pair B k)) 0 := by
    have e : HasDerivAt (fun t : ℝ => t * avg (pair B k)) (avg (pair B k)) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).mul_const (avg (pair B k))
    exact e.congr_of_eventuallyEq (Eventually.of_forall (u.test_ray r x p bs bt bd))
  have hb : avg (pair B B) = 0 := by
    change avg (pair B (T-k)) = 0
    rw [pair_sub,map_sub,hd'.unique hK,sub_self]
  have e : packT B = 0 := by
    by_contra hn
    exact (LatticeTT.fields_positive hn).ne' ((field_pair B B).trans hb)
  exact sub_eq_zero.mp (show B = 0 from congrArg (fun v => (unpack v).1) e)

def Chart.velocity (r : ℝ) (x p : Coord S) :=
  slopeT (fun t => u.P (ray r x p t)) (dual r (field p))

theorem Chart.velocity_zero (r : ℝ) (x p : Coord S) :
    u.velocity r x p 0 = dual r (field p) := by
  funext i j
  rw [Chart.velocity,slopeT,secant_zero]

theorem Chart.ray_jets (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    MatJet (fun t => u.P (ray r x p t)) (dual r (field p)) ∧
    ∃ B, MatJet (u.velocity r x p) B := by
  obtain ⟨T,B,hT,hB⟩ := matrix_jets (u.ray_regular h x p)
  obtain rfl := u.ray_tangent h x p hT
  exact ⟨hT,B,hB⟩

#print axioms Chart.ray_jets
end ADM.Quantum.LatticeChart
