import LatticeTTBase

/-! # Explicit transverse, traceless projection of a symmetric amplitude

The removed part has the form p ⊗ u + u ⊗ p + λδ. Only its first
two terms come from an infinitesimal spatial diffeomorphism. -/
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

def radial (p : Lattice) (A : Tensor ℝ) (j : I) := ∑ i, (p i:ℝ) * A i j
def moment (p : Lattice) (v : Vec ℝ) := ∑ i, (p i:ℝ) * v i

def longitudinal (p : Lattice) (u : Vec ℝ) : Tensor ℝ :=
  fun i j => (p i:ℝ) * u j + u i * (p j:ℝ)

def removed (p : Lattice) (u : Vec ℝ) (a : ℝ) : Tensor ℝ :=
  longitudinal p u + a • delta

def axial (p : Lattice) (A : Tensor ℝ) : ℝ := moment p (radial p A) / freqSq p
def tracePart (p : Lattice) (A : Tensor ℝ) : ℝ := (diag A - axial p A) / 2

def shiftPart (p : Lattice) (A : Tensor ℝ) : Vec ℝ :=
  fun i => (radial p A i - (axial p A + tracePart p A) / 2 * (p i:ℝ)) / freqSq p

def projectTT (p : Lattice) (A : Tensor ℝ) : Tensor ℝ :=
  A - removed p (shiftPart p A) (tracePart p A)

theorem decompose (p : Lattice) (A : Tensor ℝ) :
    A = projectTT p A + removed p (shiftPart p A) (tracePart p A) :=
  (sub_add_cancel _ _).symm

theorem removed_sym (p : Lattice) (u : Vec ℝ) (a : ℝ) : Sym (removed p u a) := by
  intro i j
  simp only [removed,longitudinal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,delta_sym i j]
  ring

theorem removed_trace (p : Lattice) (u : Vec ℝ) (a : ℝ) :
    diag (removed p u a) = 2 * moment p u + 3*a := by
  simp [diag,removed,longitudinal,moment,delta,Fin.sum_univ_three]
  ring

theorem removed_radial (p : Lattice) (u : Vec ℝ) (a : ℝ) (j : I) :
    radial p (removed p u a) j =
      freqSq p * u j + (moment p u + a) * (p j:ℝ) := by
  simp [radial,removed,longitudinal,moment,freqSq,delta,mul_add,mul_ite,
    Finset.sum_add_distrib,Finset.sum_mul,mul_assoc,pow_two,add_mul,mul_left_comm]
  ring

variable {p : Lattice} {A B : Tensor ℝ}

private theorem shift_moment (hp : p ≠ 0) (A : Tensor ℝ) :
    moment p (shiftPart p A) = (axial p A - tracePart p A)/2 := by
  have e : ∀ (c : ℝ), moment p (fun i =>
      (radial p A i - c * (p i:ℝ)) / freqSq p) =
      (moment p (radial p A) - c * freqSq p) / freqSq p := by
    intro c
    simp only [moment,mul_div_assoc',← Finset.sum_div,mul_sub,Finset.sum_sub_distrib]
    rw [show ∑ i, (p i:ℝ) * (c * (p i:ℝ)) = c * freqSq p by
      rw [freqSq,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
  unfold shiftPart
  rw [e]
  have h : freqSq p ≠ 0 := (freqSq_pos hp).ne'
  rw [sub_div,mul_div_cancel_right₀ _ h,← show axial p A = moment p (radial p A) / freqSq p from rfl]
  ring

theorem projected (hp : p ≠ 0) (ha : Sym A) : TT p (projectTT p A) := by
  refine ⟨fun i j => ?_,?_,fun j => ?_⟩
  · simp only [projectTT,Pi.sub_apply,ha i j,removed_sym _ _ _ i j]
  · have e (U V : Tensor ℝ) : diag (U-V) = diag U - diag V :=
      Finset.sum_sub_distrib _ _
    rw [projectTT,e,removed_trace,shift_moment hp,tracePart]
    ring
  · change radial p (projectTT p A) j = 0
    have e (U V : Tensor ℝ) : radial p (U-V) j = radial p U j - radial p V j := by
      simp only [radial,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    rw [projectTT,e,removed_radial,shift_moment hp,shiftPart,
      mul_div_cancel₀ _ (freqSq_pos hp).ne']
    ring

theorem fixed (ha : TT p A) : projectTT p A = A := by
  have e : radial p A = 0 := funext ha.2.2
  funext i j
  simp [projectTT,removed,longitudinal,shiftPart,tracePart,axial,e,ha.2.1,moment]

theorem idempotent (hp : p ≠ 0) (ha : Sym A) :
    projectTT p (projectTT p A) = projectTT p A := fixed (projected hp ha)

theorem orthogonal (ha : TT p A) (u : Vec ℝ) (a : ℝ) :
    pair A (removed p u a) = 0 := by
  have e : pair A (longitudinal p u) = 0 := by
    have first : ∑ i, ∑ j, A i j * ((p i:ℝ) * u j) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      calc
        _ = (∑ i, (p i:ℝ) * A i j) * u j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [ha.2.2,zero_mul]
    have second : ∑ i, ∑ j, A i j * (u i * (p j:ℝ)) = 0 := by
      rw [Finset.sum_comm,← first]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [ha.1 j i,mul_comm (u j)]
    simp only [pair,longitudinal,mul_add,Finset.sum_add_distrib,first,second,add_zero]
  rw [removed,pair_add,e,zero_add,pair_mul,pair_comm,pair_delta,ha.2.1,mul_zero]

theorem test_project (ha : TT p A) (B : Tensor ℝ) :
    pair A (projectTT p B) = pair A B := by
  rw [projectTT,pair_sub,orthogonal ha,sub_zero]

theorem self_adjoint (hp : p ≠ 0) (ha : Sym A) (hb : Sym B) :
    pair (projectTT p A) B = pair A (projectTT p B) := by
  rw [← test_project (projected hp ha),pair_comm,test_project (projected hp hb),pair_comm]

#print axioms projected
#print axioms idempotent
#print axioms orthogonal
#print axioms self_adjoint
end ADM.Quantum.LatticeTT
