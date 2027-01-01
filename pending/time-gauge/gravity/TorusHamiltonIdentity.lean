import TorusResponse
import PeriodicJetSpatial

/-! # The full generator changes by the symmetric average of its metric velocities -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open EinsteinKinetic (MatJet)
open LatticeShear (generator)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000


/-- Canonical metric velocity with both indices lowered. -/
def motion (z : Q) (N : R) (X : Vec R) (π : Tensor R) : Tensor R :=
  let G := g z
  N • ((2 * G.w) • (both G.q π - (half R * pair G.q π) • G.q)) + lie chart X G.q

theorem motion_eq (z : Q) (N : R) (X : Vec R) (W : State R) (Λ : ℝ) :
    motion z N X W.P =
    both (g z).q (N • (g z).velocity W (minimal Λ)) + lie chart X (g z).q := by
  simp only [motion,Metric.velocity,Metric.tau,minimal,both_mul,both_sub,(g z).lower_inverse]
  rfl

private theorem polar (z : Q) (N : R) (X : Vec R) (A B : Tensor R) :
    pair (A-B) (motion z N X A + motion z N X B) =
    2 * (N * ((g z).w * kin (g z).q A A - (g z).w * kin (g z).q B B) +
      (pair A (lie chart X (g z).q) - pair B (lie chart X (g z).q))) := by
  simp only [motion,sub_pair,pair_add,pair_mul,pair_sub,kin,
    pair_both (g z).q A B (g z).sq, pair_comm A (g z).q, pair_comm B (g z).q]
  ring
#print axioms motion_eq
#print axioms polar
theorem difference (c : ℝ) (z : Q) (N : R) (X : Vec R)
    {P B : Tensor R} (hp : Sym P) (hb : Sym B) :
    2 * (generator c N X P hp z - generator c N X B hb z) =
      avg (pair (P-B)
       (motion z N X (initial z c P hp).P + motion z N X (initial z c B hb).P)) := by
  let A := initial z c P hp
  let D := initial z c B hb
  have e : P-B = A.P-D.P := by
    change P-B = (_ + P) - (_ + B)
    abel
  rw [e,polar]
  let p := minimal (3*c^2/16)
  have h : (g z).energy A p - (g z).energy D p =
      (g z).w * kin (g z).q A.P A.P - (g z).w * kin (g z).q D.P D.P := by
    have hnorm : (g z).normGrad A = (g z).normGrad D := rfl
    have hrho : A.ρ = D.ρ := rfl
    have hv : A.V = D.V := rfl
    simp only [Metric.energy,hnorm,hrho,hv,Metric.kinetic,Metric.tau,kin,p,minimal]
    change _ = _ * (_ - constR R (1/2) * _) - _ * (_ - constR R (1/2) * _)
    ring
  rw [← h,mul_sub N, two_mul (_ + (_ - _)),map_add,map_add,map_sub,map_sub]
  change 2 * ((avg (N * (g z).energy A p) + avg (pair A.P (lie chart X (g z).q) +
      0 * chart.dir X 0)) - (avg (N * (g z).energy D p) +
      avg (pair D.P (lie chart X (g z).q) + 0 * chart.dir X 0))) = _
  simp only [zero_mul,add_zero]
  ring

#print axioms difference


end ADM.Quantum.TorusModuli.Hamilton
