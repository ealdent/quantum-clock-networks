import LatticeTTChernSymbol

/-! # The full Chern–Simons Hessian on a real lattice mode

Spatial integration by parts takes the derivative off the arbitrary test
and onto the incoming harmonic. The result is an identity of fields, so
the next Hessian can act on that output without a mode projection. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value
open ADM.Chern (cyc tr)
open Chern.Helicity (mixed hessian_field)

variable {p : Lattice} {A : Tensor ℝ}

theorem first_mode (p : Lattice) (ha : Sym A) (r : ℝ) (l i j : I) :
    firstKind chart (tensor p A r) l i j = rate p A l i j • cosine p r := by
  apply eval_ext
  intro x
  simp only [firstKind,rate,tensor,Derivation.map_smul,d_sine,map_mul,map_add,map_sub,
    map_smul,smul_eq_mul,show eval x (half R) = 1/2 from rfl]
  rw [ha l i]
  ring

private theorem curl_mode (p : Lattice) (ha : Sym A) (r : ℝ) (j k a b : I) :
    (dT chart j (slice (firstKind chart (tensor p A r)) k) -
      dT chart k (slice (firstKind chart (tensor p A r)) j)) a b =
        -(curlRate p A j k a b) • sine p r := by
  apply eval_ext
  intro x
  simp only [Pi.sub_apply,dT,slice,first_mode p ha,Derivation.map_smul,d_cosine,
    map_smul,map_sub,smul_eq_mul,curlRate]
  ring

def cosineTest (p : Lattice) (r : ℝ) (w : Tensor R) : Tensor ℝ :=
  fun i j => avg (w i j * cosine p r)

private theorem by_parts (p : Lattice) (r : ℝ) (i : I) (f : R) :
    avg (chart.d i f * sine p r) = -(p i:ℝ) * avg (f * cosine p r) := by
  have e := stokes i (f * sine p r)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sine,mul_smul_comm,map_add,
    map_smul,smul_eq_mul,mul_comm (sine p r)] at e
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_right e

private theorem rate_test (p : Lattice) (r : ℝ) {w : Tensor R} (hw : Sym w) (l i j : I) :
    avg (firstKind chart w l i j * sine p r) = -rate p (cosineTest p r w) l i j := by
  have hh (f : R) : half R * f = (1/2:ℝ) • f := (Algebra.smul_def _ _).symm
  rw [firstKind,hh,smul_mul_assoc,map_smul,smul_eq_mul,sub_mul,add_mul,
    map_sub,map_add,by_parts,by_parts,by_parts,rate]
  unfold cosineTest
  rw [hw l i]
  ring

private theorem trace_test (p : Lattice) (ha : Sym A) (r : ℝ) {w : Tensor R} (hw : Sym w)
    (i j k : I) :
    avg (tr (slice (firstKind chart w) i)
      (dT chart j (slice (firstKind chart (tensor p A r)) k) -
       dT chart k (slice (firstKind chart (tensor p A r)) j))) =
      cell p A (cosineTest p r w) i j k := by
  rw [tr,diag,cell,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [act,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [curl_mode p ha,mul_smul_comm,map_smul,smul_eq_mul,slice,rate_test p r hw]
  ring

theorem mixed_mode (p : Lattice) (ha : Sym A) (r : ℝ) {w : Tensor R} (hw : Sym w) :
    avg (mixed chart (firstKind chart (tensor p A r)) (firstKind chart w)) =
      cyc (cell p A (cosineTest p r w)) := by
  simp only [mixed,cyc,map_add,trace_test p ha r hw]

theorem phase_pair (p : Lattice) (A : Tensor ℝ) (r : ℝ) (w : Tensor R) :
    avg (pair (tensor p A (r+Real.pi/2)) w) = pair A (cosineTest p r w) := by
  simp only [pair,tensor,phase_quarter,cosineTest,map_sum,smul_mul_assoc,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (cosine p r)]

theorem chern_hessian (h : TT p A) (r : ℝ) :
    region.hess (flat 0) Chern.label (mode p A r) =
      -(freqSq p) • mode p (turn p A) (r+Real.pi/2) := by
  rw [← mode_scale]
  apply hessian_field (tensor_sym p h.1 r)
    (tensor_sym p (h.turn.scale _).1 (r+Real.pi/2))
  intro w hw
  have hs : Sym (cosineTest p r w) := by
    intro i j
    rw [cosineTest,cosineTest,hw i j]
  rw [mixed_mode p h.1 r hw,mixed_symbol h hs,phase_pair,
    pair_comm (-(freqSq p) • turn p A) (cosineTest p r w),pair_mul,pair_comm]

#print axioms mixed_mode
#print axioms chern_hessian
end ADM.Quantum.LatticeTT
