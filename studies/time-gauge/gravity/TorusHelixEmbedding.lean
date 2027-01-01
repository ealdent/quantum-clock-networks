import TorusHelixAlgebra
import LatticeTTBasis

/-! # The helical plane in the actual canonical coordinates -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {h a b : ℝ} {A B : Tensor R} {x y : R}

open TensorForm (Ray shift)
open LatticeTT (TT pol tensor)
open LocalHessian (sine sine_eval phase)

/-- Spin two uses the fundamental harmonic of the torus. -/
def ray : Ray := ⟨![1,0,0],Or.inl (by decide)⟩

def plus : Tensor ℝ := ![![0,0,0],![0,1,0],![0,0,-1]]
def cross : Tensor ℝ := ![![0,0,0],![0,0,1],![0,1,0]]

theorem plus_tt : TT ray.val plus := by
  refine ⟨?_,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [diag,Fin.sum_univ_three,plus]
  · intro j; fin_cases j <;> simp [ray,Fin.sum_univ_three,plus]

theorem cross_tt : TT ray.val cross := by
  refine ⟨?_,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [diag,Fin.sum_univ_three,cross]
  · intro j; fin_cases j <;> simp [ray,Fin.sum_univ_three,cross]

def polarized (A : Tensor ℝ) (k : Fin 2) : Coord :=
  ∑ i : Fin 2, (pair (pol ray.val i) A / 2) • modeUnit (ray,i,k)

theorem polarized_frame {M : Tensor ℝ} (hM : TT ray.val M) (k : Fin 2) :
    frame (polarized M k) = tensor ray.val M (shift k) := by
  rw [polarized,map_sum]
  simp only [map_smul,Project.frame_wave,LatticeAtlas.atomTT]
  have he := LatticeTT.pol_expand (TensorForm.forward_ne ray.property) hM
  funext i j
  conv_rhs => rw [tensor,he]
  simp only [Finset.sum_apply,tensor,Pi.smul_apply,smul_eq_mul,Finset.sum_smul,smul_smul]

def oscillation := polarized plus 1 + polarized cross 0

theorem frame_oscillation : frame oscillation = screw 0 0 1 := by
  rw [oscillation,map_add,polarized_frame plus_tt,polarized_frame cross_tt]
  have h₀ : sine ray.val (shift 0) = sn 0 := by
    apply eval_ext; intro p; simp [sine_eval,phase,shift,ray,Fin.sum_univ_three]
  have h₁ : sine ray.val (shift 1) = cs 0 := by
    apply eval_ext; intro p
    simp [sine_eval,phase,shift,ray,Fin.sum_univ_three,Real.sin_add_pi_div_two]
  funext i j
  apply eval_ext; intro p
  fin_cases i <;> fin_cases j <;> simp [tensor,h₀,h₁,screw,plus,cross]

def anisotropy : Coord := (TorusModuli.project (screw (-2) 1 0),0)

theorem frame_anisotropy : frame anisotropy = screw (-2) 1 0 := by
  rw [frame_apply]
  change TorusModuli.uniform (TorusModuli.project _) + LatticeAtlas.synthesize 0 = _
  rw [map_zero,add_zero]
  apply TorusModuli.uniform_project
  refine ⟨screw_sym _ _ _,?_,?_⟩
  · rw [screw_trace]; apply eval_ext; intro p; simp
  · intro i j
    apply eval_ext; intro p
    fin_cases i <;> fin_cases j <;> simp [screw]

abbrev Plane := ℝ × ℝ

def put : Plane →L[ℝ] Coord :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight anisotropy +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight oscillation

theorem put_apply (x : Plane) : put x = x.1 • anisotropy + x.2 • oscillation := rfl

theorem frame_put (x : Plane) : frame (put x) = screw (-2*x.1) x.1 x.2 := by
  rw [put_apply,map_add,map_smul,map_smul,frame_oscillation,frame_anisotropy,
    screw_scale,screw_scale,screw_add]
  simp [mul_comm]

#print axioms frame_oscillation
#print axioms frame_put

end ADM.Quantum.TorusAtlas.Helix
