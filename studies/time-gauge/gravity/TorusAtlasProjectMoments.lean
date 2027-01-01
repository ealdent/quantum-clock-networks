import TorusAtlasProjectDensity
import LatticeTTBasis

/-! # The flat TT equations pass to every real Fourier coefficient -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Project
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open TorusModuli (matrix basis)
open LatticeTT (d_cosine pol_expand phase_quarter)
variable {A Z : Tensor R}

theorem orthogonal (hz : Complement Z) (h : Free A) : avg (pair A Z) = 0 :=
  hz.cut A h.sym h.trace h.div

def moment (A : Tensor R) (f : R) : Tensor ℝ := fun i j => avg (A i j * f)

theorem sym_moment (h : Free A) (f : R) : Sym (moment A f) := by
  intro i j
  rw [moment,moment,h.sym i j]

theorem trace_moment (h : Free A) (f : R) : diag (moment A f) = 0 := by
  have e := h.trace
  rw [pair_delta,diag] at e
  simp only [diag,moment,← map_sum,← Finset.sum_mul,e,zero_mul,map_zero]

theorem parts_cosine (p : Lattice) (r : ℝ) (i : I) (f : R) :
    avg (chart.d i f * cosine p r) = (p i:ℝ) * avg (f * sine p r) := by
  have e := stokes i (f * cosine p r)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_cosine,mul_smul_comm,map_add,
    map_smul,smul_eq_mul,mul_comm (cosine p r),neg_mul] at e
  linarith only [e]

theorem tt_moment (h : Free A) (p : Lattice) (r : ℝ) : TT p (moment A (sine p r)) := by
  refine ⟨sym_moment h _,trace_moment h _,fun j => ?_⟩
  have e : ∑ i, chart.d i (A i j) = 0 := congrFun h.div j
  simp only [moment,← parts_cosine,← map_sum,← Finset.sum_mul,e,zero_mul,map_zero]

theorem wave_moment (A : Tensor R) (p : Lattice) (B : Tensor ℝ) (r : ℝ) :
    pair B (moment A (sine p r)) = avg (pair (tensor p B r) A) := by
  simp only [pair,moment,tensor,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,mul_comm (sine p r)]

theorem constant_moment (A : Tensor R) (x : Hom) :
    pair (matrix x) (moment A 1) = avg (pair (uniform x) A) := by
  simp only [pair,moment,TorusModuli.uniform,smul_mul_assoc,one_mul,mul_one,map_sum,map_smul,
    smul_eq_mul]

theorem mean_identity (h : Free A) : matrix (TorusModuli.project A) = moment A 1 := by
  obtain ⟨x,hx,_⟩ := TorusModuli.matrix_complete (sym_moment h 1) (trace_moment h 1)
  have e : TorusModuli.project A = x := by
    funext i
    change avg (pair (uniform (Pi.single i 1)) A) = _
    rw [← constant_moment,← hx,TorusModuli.matrix_pair]
    simp [Pi.single_apply]
  rw [e,hx]

def readout (A : Tensor R) (i : Index) : ℝ := avg (pair (atomTT i) A)

theorem readout_eq (A : Tensor R) (i : Index) :
    readout A i = TensorForm.amplitude i (packT A) := by
  rw [readout,← field_pair,atom_pack]
  rfl

theorem forward_moment (h : Free A) (p : TensorForm.Ray) (b : Fin 2) :
    moment A (sine p.val (TensorForm.shift b)) =
      ∑ j : Fin 2, (readout A (p,j,b)/2) • pol p.val j := by
  rw [pol_expand (TensorForm.forward_ne p.property) (tt_moment h _ _)]
  simp only [wave_moment]
  rfl

#print axioms orthogonal
#print axioms mean_identity
#print axioms forward_moment
end ADM.Quantum.TorusAtlas.Project
