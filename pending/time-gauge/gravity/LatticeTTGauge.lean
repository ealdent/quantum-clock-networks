import LatticeTTProject
import LatticeTTNorm

/-! # Interpretation of the Fourier projector on the ADM fields

Its kernel at a fixed nonzero wavevector is exactly the set of metric
modes expressible as a spatial shift plus pure trace. For the necessity
direction, both tests may have arbitrary spatial dependence. -/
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

theorem norm_positive {A : Tensor ℝ} (ha : A ≠ 0) : 0 < pair A A := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,?_⟩
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨j,Finset.mem_univ _,mul_self_pos.mpr hj⟩

theorem zero_of_norm {A : Tensor ℝ} (ha : pair A A = 0) : A = 0 :=
  by_contra fun h => (norm_positive h).ne' ha

def shiftVector (p : Lattice) (u : Vec ℝ) (r : ℝ) : Vec R :=
  fun i => -(u i) • cosine p r

theorem shift_mode (p : Lattice) (u : Vec ℝ) (r : ℝ) :
    (tangent (shiftVector p u r)).X (flat 0) = mode p (longitudinal p u) r := by
  have hd (i j : I) : chart.d i (shiftVector p u r j) = ((p i:ℝ)*u j) • sine p r := by
    rw [shiftVector,Derivation.map_smul,d_cosine,smul_smul,neg_mul_neg,mul_comm]
  rw [tangent_X,Symbol.v,flat_phi,flat_q,mode]
  congr 2
  · funext i j
    have hd0 (l : I) : chart.d l ((delta : Tensor R) i j) = 0 := by
      by_cases he : i = j <;> simp [delta,he]
    simp only [lie,hd0,mul_zero,zero_add,Finset.sum_add_distrib]
    simp only [delta,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    rw [hd,hd,tensor,longitudinal,add_smul,mul_comm (u i)]
  · simp [Electric.Chart.dir]

theorem trace_mode (p : Lattice) (a r : ℝ) :
    mode p (a • delta) r = pack ((a • sine p r) • delta,0) := by
  rw [mode]
  congr 2
  funext i j
  by_cases h : i = j <;> simp [tensor,delta,h]

theorem removed_mode (p : Lattice) (u : Vec ℝ) (a r : ℝ) :
    mode p (removed p u a) r =
      (tangent (shiftVector p u r)).X (flat 0) + pack ((a • sine p r) • delta,0) := by
  rw [removed,mode_add,shift_mode,trace_mode]

theorem mode_decompose (p : Lattice) (A : Tensor ℝ) (r : ℝ) :
    mode p A r = mode p (projectTT p A) r +
      ((tangent (shiftVector p (shiftPart p A) r)).X (flat 0) +
        pack ((tracePart p A • sine p r) • delta,0)) := by
  rw [← removed_mode,← mode_add,← decompose]

variable {p : Lattice} {A : Tensor ℝ}

theorem project_zero_iff (hp : p ≠ 0) (ha : Sym A) :
    projectTT p A = 0 ↔ ∃ u a, A = removed p u a := by
  constructor
  · intro h
    refine ⟨shiftPart p A,tracePart p A,?_⟩
    simpa only [h,zero_add] using decompose p A
  · rintro ⟨u,a,h⟩
    have he := orthogonal (projected hp ha) u a
    rw [← h,← test_project (projected hp ha)] at he
    exact zero_of_norm he

theorem projection_criterion (hp : p ≠ 0) (ha : Sym A) (r : ℝ) :
    projectTT p A = 0 ↔ ∃ (X : Vec R) (f t : R),
      mode p A r = (tangent X).X (flat 0) + pack (f • delta,t) := by
  constructor
  · intro h
    obtain ⟨u,a,he⟩ := (project_zero_iff hp ha).mp h
    refine ⟨shiftVector p u r,a • sine p r,0,?_⟩
    rw [he,removed_mode]
  · rintro ⟨X,f,t,h⟩
    have he := congrArg (pairing (mode p (projectTT p A) r)) h
    have ht := projected hp ha
    rw [map_add,shift_zero hp ht,trace_zero ht,add_zero,pairing_mode hp,
      sub_self,Real.cos_zero,mul_one,← test_project ht] at he
    exact zero_of_norm (by linarith)

theorem not_shift_trace (hp : p ≠ 0) (h : TT p A) (ha : A ≠ 0) (r : ℝ)
    (X : Vec R) (f t : R) :
    mode p A r ≠ (tangent X).X (flat 0) + pack (f • delta,t) := by
  intro he
  exact ha ((fixed h).symm.trans ((projection_criterion hp h.1 r).mpr ⟨X,f,t,he⟩))

#print axioms mode_decompose
#print axioms projection_criterion
#print axioms not_shift_trace
end ADM.Quantum.LatticeTT
