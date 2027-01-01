import LocalHessianModes
import HJTensorHessian

/-! # Metric tensor modes in any integer direction

Each direction is a real mode in the actual tangent space of positive
metrics, with zero scalar increment. The real phase includes both pure
trigonometric quadratures. -/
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

abbrev Lattice := LocalHessian.Lattice

def freqSq (p : Lattice) : ℝ := ∑ i, (p i:ℝ)^2
def freq (p : Lattice) : ℝ := Real.sqrt (freqSq p)

theorem freqSq_nonneg (p : Lattice) : 0 ≤ freqSq p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem freqSq_pos {p : Lattice} (hp : p ≠ 0) : 0 < freqSq p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  have hv : (p i:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hv⟩

theorem freq_pos {p : Lattice} (hp : p ≠ 0) : 0 < freq p :=
  Real.sqrt_pos.mpr (freqSq_pos hp)

theorem freq_sq (p : Lattice) : freq p ^ 2 = freqSq p :=
  Real.sq_sqrt (freqSq_nonneg p)

def TT (p : Lattice) (A : Tensor ℝ) : Prop :=
  Sym A ∧ diag A = 0 ∧ ∀ j, ∑ i, (p i:ℝ) * A i j = 0

def tensor (p : Lattice) (A : Tensor ℝ) (r : ℝ) : Tensor R :=
  fun i j => A i j • sine p r

def mode (p : Lattice) (A : Tensor ℝ) (r : ℝ) : Fields J := pack (tensor p A r,0)

theorem d_sine (p : Lattice) (r : ℝ) (i : I) :
    chart.d i (sine p r) = (p i:ℝ) • cosine p r := by
  have h : LocalHessian.S p r 1 = sine p r := by
    apply eval_ext
    intro x
    simp [LocalHessian.S_eval,sine_eval]
  have g : LocalHessian.C p r 1 = cosine p r := by
    apply eval_ext
    intro x
    simp [LocalHessian.C_eval,cosine_eval]
  simpa only [h,g,Nat.cast_one,one_mul] using LocalHessian.dS p r 1 i

theorem phase_quarter (p : Lattice) (r : ℝ) :
    sine p (r+Real.pi/2) = cosine p r := by
  apply eval_ext
  intro x
  rw [sine_eval,cosine_eval,← add_assoc,Real.sin_add_pi_div_two]

theorem cosine_quarter (p : Lattice) (r : ℝ) :
    cosine p (r+Real.pi/2) = -sine p r := by
  apply eval_ext
  intro x
  rw [cosine_eval,map_neg,sine_eval,← add_assoc,Real.cos_add_pi_div_two]

theorem d_cosine (p : Lattice) (r : ℝ) (i : I) :
    chart.d i (cosine p r) = -(p i:ℝ) • sine p r := by
  rw [← phase_quarter,d_sine,cosine_quarter,neg_smul,smul_neg]

variable {p : Lattice} {A : Tensor ℝ}

theorem tensor_sym (p : Lattice) (h : Sym A) (r : ℝ) : Sym (tensor p A r) :=
  fun i j => congrArg (· • sine p r) (h i j)

theorem tensor_trace (h : TT p A) (r : ℝ) : pair delta (tensor p A r) = 0 := by
  rw [pair_delta,diag]
  simp only [tensor,← Finset.sum_smul]
  rw [show (∑ i, A i i) = 0 from h.2.1,zero_smul]

theorem tensor_div (h : TT p A) (r : ℝ) : divT chart (tensor p A r) = 0 := by
  funext j
  simp only [divT,tensor,Derivation.map_smul,d_sine,smul_smul,← Finset.sum_smul]
  have e : ∑ i, A i j * (p i:ℝ) = 0 := by
    simp_rw [mul_comm _ (p _:ℝ)]
    exact h.2.2 j
  rw [e,zero_smul,Pi.zero_apply]

theorem laplacian (p : Lattice) (A : Tensor ℝ) (r : ℝ) (i j : I) :
    ∑ k, chart.d k (chart.d k (tensor p A r i j)) =
      -(freqSq p) • tensor p A r i j := by
  simp only [tensor,Derivation.map_smul,d_sine,d_cosine,smul_smul,← Finset.sum_smul]
  congr 1
  rw [freqSq,← Finset.sum_neg_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem potential_hessian (p : Lattice) {A : Tensor ℝ} (h : TT p A) (r : ℝ) :
    region.hess (flat 0) (HJ.U 1) (mode p A r) = (freqSq p/2) • mode p A r :=
  HJ.U_hess_transverse (tensor_sym p h.1 r) (tensor_trace h r) (tensor_div h r)
    (laplacian p A r)

theorem kernel_mode (h : TT p A) (r : ℝ) :
    (kernel 1).A (flat 0) (mode p A r) = mode p A r :=
  HJ.kernel_traceless (tensor_trace h r)

theorem mode_scale (p : Lattice) (A : Tensor ℝ) (r a : ℝ) :
    mode p (a • A) r = a • mode p A r := by
  funext j
  rcases j with _ | ⟨i,j⟩
  · exact (smul_zero a).symm
  exact mul_smul a (A i j) (sine p r)

theorem mode_add (p : Lattice) (A B : Tensor ℝ) (r : ℝ) :
    mode p (A+B) r = mode p A r + mode p B r := by
  funext j
  rcases j with _ | ⟨i,j⟩
  · exact (zero_add (0:R)).symm
  exact add_smul (A i j) (B i j) (sine p r)

#print axioms potential_hessian
#print axioms kernel_mode
end ADM.Quantum.LatticeTT
