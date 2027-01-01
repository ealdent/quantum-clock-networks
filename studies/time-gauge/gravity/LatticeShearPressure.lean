import LatticeShearPlanar

/-! # Exact extraction of the quadratic part of the force density -/
noncomputable section
namespace ADM.Quantum.LatticeShear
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
open LatticeChart
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)


variable {k : Lattice} {p : Coord S}

theorem projected (h : Inside 0 u.t ((0,0,p) : Input S)) (hk : k ≠ 0)
    (hp : Planar k p) :
    pair (shear k) (u.P (0,0,p)) =
      pair delta (u.P (0,0,p)) - avg (pair delta (u.P (0,0,p))) • (1:R) := by
  have hL := invariant_longitudinal (invariant_P u h hp) (flat_div u h)
  have hP := chart_momentum u (shear_probe hk) (0,0,p)
  rw [shear_entry,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hP
  rw [shear_entry,hP,← smul_smul,← hL]

def pressure (k : Lattice) (A : Tensor R) : R :=
  bending (shear k) A - (kin delta A A - avg (kin delta A A) • (1:R))

theorem on_shell (h : Inside 0 u.t ((0,0,p) : Input S)) (hk : k ≠ 0) (hp : Planar k p) :
    density c (shear k) (u.P (0,0,p)) = pressure k (u.P (0,0,p)) := by
  rw [density,pressure,projected u h hk hp,smul_sub,← flat_trace u h,map_smul,smul_eq_mul,
    smul_smul]

theorem pressure_scale (k : Lattice) (A : Tensor R) (t : ℝ) :
    pressure k (t • A) = t^2 • pressure k A := by
  have h : act (t • A) (t • A) = t^2 • act A A := by
    funext i j
    simp only [act,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,← Finset.smul_sum,smul_smul,sq]
  rw [pressure,pressure,bending,bending,h,pair_rate,pair_rate,pair_rate,kin_scale_left,
    kin_scale_right,smul_smul,← sq,map_smul,smul_eq_mul,smul_sub,smul_sub,smul_sub,
    smul_smul,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,← sq]

theorem pressure_zero (u : LatticeChart.Chart S 0 c) (hp : Planar k p) :
    pressure k (u.velocity 0 0 p 0) =
      pair (field p) (field p) + avg (pair (field p) (field p)) • (1:R) := by
  rw [velocity_zero,pressure,hp.bending,kin,delta_both,(field_trig p).trace,mul_zero,mul_zero,
    sub_zero]
  ring

def integrand (k : Lattice) (p : Coord S) (t : ℝ) : R := pressure k (u.velocity 0 0 p t)

def response (k : Lattice) (p : Coord S) (t : ℝ) (N : R) (X : Vec R) :=
  force c N X (shear k) (u.P (0,0,t • p)) (u.sym _)

theorem response_eq (hk : k ≠ 0) (hp : Planar k p)
    {t : ℝ} (h : Inside 0 u.t ((0,0,t • p) : Input S)) (N : R) (X : Vec R) :
    response u k p t N X = -t^2 * avg (N * integrand u k p t) := by
  rw [response,flat_force u h (shear_probe hk),on_shell u h hk (hp.scale t),factor_P,
    pressure_scale,mul_smul_comm,map_smul,smul_eq_mul,neg_mul,integrand]

#print axioms on_shell
#print axioms response_eq
end ADM.Quantum.LatticeShear
