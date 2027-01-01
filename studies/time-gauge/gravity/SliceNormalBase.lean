import SliceFrame

/-! # A unit timelike normal and the spacelike differential span the event tangent space -/
noncomputable section
namespace ADM.Slice
open Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 960000

namespace Frame
variable (f : Frame) {z : Jet}

private theorem split_kernel (hz : z ∈ f.dom) {r : ℝ} {u : X}
    (h : r • f.n z + z.2 u = 0) : r = 0 ∧ u = 0 := by
  have he := congrArg (f.g z.1 (f.n z)) h
  rw [map_add,map_smul,f.unit z hz,f.orth z hz,map_zero,smul_eq_mul] at he
  have hr : r = 0 := by linarith
  rw [hr,zero_smul,zero_add] at h
  refine ⟨hr,?_⟩
  by_contra hu
  have hp := f.pos z hz u hu
  rw [h,map_zero] at hp
  exact (lt_irrefl 0) hp

/-- Only finite dimensionality and the opposite signs of the two blocks
are needed for surjectivity. -/
theorem split (hz : z ∈ f.dom) (v : V) : ∃ r : ℝ, ∃ u : X, v = r • f.n z + z.2 u := by
  let T : V →ₗ[ℝ] V :=
    { toFun := fun w => w.1 • f.n z + z.2 w.2
      map_add' := by
        intro w w'
        simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add]
        exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro r w
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,smul_smul,RingHom.id_apply,
          smul_eq_mul] }
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    rintro ⟨r,u⟩ h
    obtain ⟨hr,hu⟩ := f.split_kernel hz (r:=r) (u:=u) h
    exact Prod.ext hr hu
  obtain ⟨⟨r,u⟩,h⟩ := LinearMap.surjective_of_injective hi v
  exact ⟨r,u,h.symm⟩

/-- Normal and tangential pairings separate vectors on the patch. -/
theorem pair_ext (hz : z ∈ f.dom) {v w : V}
    (hn : f.g z.1 v (f.n z) = f.g z.1 w (f.n z))
    (ht : ∀ x : X, f.g z.1 v (z.2 x) = f.g z.1 w (z.2 x)) : v = w := by
  obtain ⟨r,u,h⟩ := f.split hz (v-w)
  have h₁ : f.g z.1 (f.n z) (v-w) = 0 := by
    rw [f.sym z hz,map_sub,ContinuousLinearMap.sub_apply,hn,sub_self]
  rw [h,map_add,map_smul,f.unit z hz,f.orth z hz,smul_eq_mul] at h₁
  have hr : r = 0 := by linarith
  rw [hr,zero_smul,zero_add] at h
  have h₂ : f.g z.1 (v-w) (z.2 u) = 0 := by
    rw [map_sub,ContinuousLinearMap.sub_apply,ht u,sub_self]
  rw [h] at h₂
  have hu : u = 0 := by
    by_contra hne
    exact (f.pos z hz u hne).ne h₂.symm
  rw [hu,map_zero] at h
  exact sub_eq_zero.mp h

/-- Explicit normal and tangential coefficients for an arbitrary vector. -/
theorem split_formula (hz : z ∈ f.dom) (v : V) :
    v = (-(f.g z.1 v (f.n z))) • f.n z +
      z.2 (f.up z ((f.g z.1 v).comp z.2)) := by
  apply f.pair_ext hz
  · rw [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      f.unit z hz,f.sym z hz (z.2 _) _,f.orth z hz]
    simp
  · intro x
    rw [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      f.orth z hz,f.raise z hz,smul_zero,zero_add,ContinuousLinearMap.comp_apply]

end Frame
#print axioms Frame.split
#print axioms Frame.pair_ext
#print axioms Frame.split_formula
end ADM.Slice
