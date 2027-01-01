import TorusAtlasProjectTorus

/-! # Uniform trigonometric approximation and scalar mode detection -/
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

open Set

def trig : Subalgebra ℝ C(CircleCube,ℝ) where
  carrier := {f | ∃ a : R, Trig a ∧ ∀ x : Point, f (point x) = eval x a}
  add_mem' := by
    rintro f g ⟨a,ha,e⟩ ⟨b,hb,w⟩
    exact ⟨_,ha.add hb,fun x => by rw [ContinuousMap.add_apply,e,w,map_add]⟩
  mul_mem' := by
    rintro f g ⟨a,ha,e⟩ ⟨b,hb,w⟩
    exact ⟨_,ha.mul hb,fun x => by rw [ContinuousMap.mul_apply,e,w,map_mul]⟩
  algebraMap_mem' := fun r => ⟨_,Trig.constant r,fun _ => by rw [constR,AlgHom.commutes]; rfl⟩

theorem trig_separates : trig.SeparatesPoints := by
  intro x y h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt Subtype.ext h)
  let q : C(CircleCube,ℝ) := ⟨fun z => z.val i,(continuous_apply i).comp continuous_subtype_val⟩
  exact ⟨q,⟨q,⟨i.val,i.property,fun _ => rfl⟩,rfl⟩,hi⟩

theorem uniform_approximation (a : R) {ε : ℝ} (he : 0 < ε) :
    ∃ g : R, Trig g ∧ ∀ x : Point, |eval x g - eval x a| < ε := by
  obtain ⟨f,h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    trig trig_separates (downstairs a) (downstairs_continuous a) ε he
  obtain ⟨g,hg,r⟩ := f.property
  refine ⟨g,hg,fun x => ?_⟩
  simpa only [r,downstairs_point,Real.norm_eq_abs] using h (point x)

theorem scalar_zero {a : R} (h : ∀ b : R, Trig b → avg (a*b) = 0) : a = 0 := by
  apply avg_square
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra! e
  let C := |avg (1+a^2)| + 1
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨g,hg,hx⟩ := uniform_approximation a (div_pos e hc)
  have h1 := LatticeExact.test_bound a (a-g) (M := |avg (a*a)| / C) (fun x => by
    rw [map_sub,abs_sub_comm]
    exact (hx x).le)
  rw [mul_sub,map_sub,h _ hg,sub_zero] at h1
  have h2 : avg (1+a^2) < C := (le_abs_self _).trans_lt (lt_add_one _)
  exact (h1.trans_lt (mul_lt_mul_of_pos_left h2 (div_pos e hc))).ne
    (div_mul_cancel₀ _ hc.ne').symm

#print axioms uniform_approximation
#print axioms scalar_zero
end ADM.Quantum.TorusAtlas.Project
