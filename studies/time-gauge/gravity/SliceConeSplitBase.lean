import SliceNormalBase

/-! # Normal and spatial components in a reference frame at an arbitrary common jet -/
noncomputable section
namespace ADM.Slice.Cone

variable {f g : Frame} {z : Jet}

/-- Tangential coordinates relative to the normal of the reference frame. -/
def pull (f : Frame) (z : Jet) : V →L[ℝ] X :=
  (f.up z).comp ((f.g z.1).flip.comp z.2).flip

/-- The signed normal component in the same frame. -/
def timeForm (f : Frame) (z : Jet) : V →L[ℝ] ℝ := -(f.g z.1 (f.n z))

theorem pull_apply (f : Frame) (z : Jet) (v : V) :
    pull f z v = f.up z ((f.g z.1 v).comp z.2) := by
  rw [pull,ContinuousLinearMap.comp_apply]
  congr 1

theorem timeForm_normal (hz : z ∈ f.dom) : timeForm f z (f.n z) = 1 := by
  rw [timeForm,ContinuousLinearMap.neg_apply,f.unit z hz,neg_neg]

theorem timeForm_space (hz : z ∈ f.dom) (x : X) : timeForm f z (z.2 x) = 0 := by
  rw [timeForm,ContinuousLinearMap.neg_apply,f.orth z hz,neg_zero]

theorem split (hz : z ∈ f.dom) (v : V) :
    timeForm f z v • f.n z + z.2 (pull f z v) = v := by
  rw [timeForm,ContinuousLinearMap.neg_apply,f.sym z hz (f.n z) v,pull_apply]
  exact (f.split_formula hz v).symm

theorem tangent_injective (hz : z ∈ f.dom) : Function.Injective z.2 := by
  apply (injective_iff_map_eq_zero z.2).mpr
  intro x hx
  by_contra h
  have hp := f.pos z hz x h
  rw [hx,map_zero] at hp
  exact lt_irrefl _ hp

theorem pull_normal (hz : z ∈ f.dom) : pull f z (f.n z) = 0 := by
  have hn := split hz (f.n z)
  rw [timeForm_normal hz,one_smul,add_eq_left] at hn
  apply tangent_injective hz
  rw [hn,map_zero]

theorem pull_space (hz : z ∈ f.dom) (x : X) : pull f z (z.2 x) = x := by
  apply tangent_injective hz
  simpa only [timeForm_space hz,zero_smul,zero_add] using split hz (z.2 x)

theorem pull_comp (hz : z ∈ f.dom) : (pull f z).comp z.2 = ContinuousLinearMap.id ℝ X :=
  ContinuousLinearMap.ext (pull_space hz)

theorem timeForm_comp (hz : z ∈ f.dom) : (timeForm f z).comp z.2 = 0 :=
  ContinuousLinearMap.ext (timeForm_space hz)

/-- A second unit normal cannot lie in the common tangential subspace. -/
theorem timeForm_ne (hz : z ∈ f.dom) (hg : z ∈ g.dom) : timeForm f z (g.n z) ≠ 0 := by
  intro he
  have hm := split hz (g.n z)
  rw [he,zero_smul,zero_add] at hm
  have ho := g.orth z hg (pull f z (g.n z))
  rw [hm,g.unit z hg] at ho
  norm_num at ho

#print axioms split
#print axioms pull_normal
#print axioms pull_comp
#print axioms timeForm_comp
#print axioms timeForm_ne

end ADM.Slice.Cone
