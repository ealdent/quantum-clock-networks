import TorusAtlasProjectMoments

/-! # Smooth TT fields are determined by homogeneous and standing-wave readings -/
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

open LatticeTT (phase_quarter)
variable {A B : Tensor R}

theorem arbitrary_phase (p : Lattice) (r : ℝ) :
    sine p r = Real.cos r • sine p 0 + Real.sin r • cosine p 0 := by
  apply eval_ext
  intro x
  simp only [sine_eval,cosine_eval,map_add,map_smul,smul_eq_mul,add_zero,Real.sin_add]
  ring

theorem reversed_phase (p : Lattice) (r : ℝ) : sine p r = -sine (-p) (-r) := by
  apply eval_ext
  intro x
  have e : phase (-p) x = -phase p x := by simp [phase,Finset.sum_neg_distrib]
  rw [sine_eval,map_neg,sine_eval,e,← neg_add,Real.sin_neg,neg_neg]

theorem scalar_modes {f : R} (h0 : avg (f*1) = 0)
    (h : ∀ (p : TensorForm.Ray) (b : Fin 2), avg (f * sine p.val (TensorForm.shift b)) = 0) :
    f = 0 := by
  have allp (p : TensorForm.Ray) (r : ℝ) : avg (f * sine p.val r) = 0 := by
    have a : avg (f * sine p.val 0) = 0 := h p 0
    have b : avg (f * sine p.val (Real.pi/2)) = 0 := h p 1
    rw [arbitrary_phase,← phase_quarter,zero_add,mul_add,mul_smul_comm,mul_smul_comm,
      map_add,map_smul,map_smul,a,b,smul_zero,smul_zero,zero_add]
  apply scalar_zero
  intro y hy
  induction hy with
  | one => exact h0
  | wave p hp r =>
    by_cases hr : TensorForm.Forward p
    · exact allp ⟨p,hr⟩ r
    · have he : TensorForm.Forward (-p) := by
        by_contra e
        exact hr ((TensorForm.forward_iff hp).mpr e)
      rw [reversed_phase,show f * -sine (-p) (-r) = -(f * sine (-p) (-r)) by ring,map_neg]
      exact neg_eq_zero.mpr (allp ⟨-p,he⟩ _)
  | add _ _ ha hb => rw [mul_add,map_add,ha,hb,zero_add]
  | scale t _ ha => rw [mul_smul_comm,map_smul,ha,smul_zero]

theorem free_ext (ha : Free A) (hb : Free B)
    (hm : ∀ j : Fin 5, avg (pair (TorusModuli.basis j) A) =
      avg (pair (TorusModuli.basis j) B))
    (hw : ∀ i : Index, avg (pair (atomTT i) A) = avg (pair (atomTT i) B)) : A = B := by
  have e : TorusModuli.project A = TorusModuli.project B := funext hm
  have g : moment A 1 = moment B 1 := by rw [← mean_identity ha,← mean_identity hb,e]
  have u : readout A = readout B := funext hw
  funext l k
  apply sub_eq_zero.mp
  apply scalar_modes
  · rw [sub_mul,map_sub,sub_eq_zero]
    exact congrFun (congrFun g l) k
  intro p b
  have v : moment A (sine p.val (TensorForm.shift b)) =
      moment B (sine p.val (TensorForm.shift b)) := by
    rw [forward_moment ha,forward_moment hb,u]
  rw [sub_mul,map_sub,sub_eq_zero]
  exact congrFun (congrFun v l) k

theorem free_zero (ha : Free A)
    (hm : ∀ j : Fin 5, avg (pair (TorusModuli.basis j) A) = 0)
    (hw : ∀ i : Index, avg (pair (atomTT i) A) = 0) : A = 0 := by
  have h := ha.scale 0
  rw [zero_smul] at h
  exact free_ext ha h (fun j => by rw [hm]; simp [pair]) (fun i => by rw [hw]; simp [pair])

#print axioms free_ext
#print axioms free_zero
end ADM.Quantum.TorusAtlas.Project
