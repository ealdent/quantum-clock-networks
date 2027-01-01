import SliceEndpointGeometryBase
import SliceContinuousAlgebra
import SliceConeRecoverSix

/-! # Equality of the six bands is equality of the marked geometry -/
noncomputable section
namespace ADM.Slice.Endpoint
open Cone ContinuousMeter
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {z : Jet}

variable {f g : Frame}

omit [TopologicalSpace Ω] in
theorem up_of_metric (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (he : f.g z.1 = g.g z.1) : f.up z = g.up z := by
  have hi : Lorentz.induced f.g z = Lorentz.induced g.g z := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    rw [Lorentz.induced_apply,Lorentz.induced_apply,he]
  exact up_of_six hf hg ((induced_iff_six hf hg).mp hi)

omit [TopologicalSpace Ω] in
/-- The normal choice is fixed by any single covector positive on both
normals. It need not itself be a unit time form of either frame. -/
theorem normal_of_metric (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (he : f.g z.1 = g.g z.1) {α : V →L[ℝ] ℝ}
    (hp : 0 < α (f.n z)) (hq : 0 < α (g.n z)) : f.n z = g.n z := by
  have hu : (f.g z.1 (g.n z)).comp z.2 = 0 := by
    rw [he]
    exact ContinuousLinearMap.ext (g.orth z hg)
  have hs := f.split_formula hf (g.n z)
  rw [hu,map_zero,map_zero,add_zero] at hs
  let k := -f.g z.1 (g.n z) (f.n z)
  change g.n z = k • f.n z at hs
  have hpos : 0 < k := by
    rw [hs,map_smul,smul_eq_mul] at hq
    exact pos_of_mul_pos_left hq hp.le
  have hb := g.unit z hg
  rw [← he,hs,map_smul,map_smul,ContinuousLinearMap.smul_apply,f.unit z hf,
    smul_eq_mul,smul_eq_mul] at hb
  have hk : k = 1 := by nlinarith only [hb,hpos]
  rwa [hk,one_smul,eq_comm] at hs

variable (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
    (hr : ∀ ξ, 0 < timeForm (F ξ₀) z ((F ξ).n z))

/-- Agreement at the event and on its oriented normal entails agreement
of the three scalar coordinates in every direction. -/
theorem geometry_same {ξ η : Ω} {l : Cov} (hl : l ≠ 0)
    (he : ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z)) :
    let p := geometry H hz ξ₀ hr hl
    p.r ξ = p.r η ∧ p.a ξ = p.a η ∧ p.b ξ = p.b η := by
  obtain ⟨hg,hn⟩ := Prod.mk.inj he
  have hu := up_of_metric (hz ξ) (hz η) hg
  simp only [geometry_r,geometry_a,geometry_b,hn,hu,and_self]

/-- The rate and the two characteristic endpoints recover the spatial
shift and directional inverse-metric entry at this jet. -/
theorem geometry_data {ξ η : Ω} {l : Cov} (hl : l ≠ 0)
    (he : let p := geometry H hz ξ₀ hr hl
          p.r ξ = p.r η ∧ p.a ξ = p.a η ∧ p.b ξ = p.b η) :
    timeForm (F ξ₀) z ((F ξ).n z) = timeForm (F ξ₀) z ((F η).n z) ∧
    l (pull (F ξ₀) z ((F ξ).n z)) = l (pull (F ξ₀) z ((F η).n z)) ∧
    l ((F ξ).up z l) = l ((F η).up z l) := by
  simp only [geometry_r,geometry_a,geometry_b] at he
  obtain ⟨h₀,h₁,h₂⟩ := he
  rw [← h₀] at h₁ h₂
  exact ⟨h₀,recover_speeds (hr ξ).ne' (directional_pos (hz ξ) hl)
    (directional_pos (hz η) hl) h₁ h₂⟩

/-- Only the upper triangle is needed. Its diagonal gives the three
coordinates of each normal's spatial projection. -/
theorem geometry_six_iff {ξ η : Ω} :
    (∀ i j : Fin 3, i ≤ j →
      let p := geometry H hz ξ₀ hr (ray_ne i j)
      p.r ξ = p.r η ∧ p.a ξ = p.a η ∧ p.b ξ = p.b η) ↔
    ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z) := by
  refine ⟨fun h => ?_,fun he i j _ => geometry_same H hz ξ₀ hr (ray_ne i j) he⟩
  have hd (i j : Fin 3) (hij : i ≤ j) :=
    geometry_data H hz ξ₀ hr (ray_ne i j) (h i j hij)
  have he₀ := (hd 0 0 le_rfl).1
  have hx : pull (F ξ₀) z ((F ξ).n z) = pull (F ξ₀) z ((F η).n z) := by
    funext i
    have hi := (hd i i le_rfl).2.1
    simp only [ray,axisCov,ContinuousLinearMap.add_apply,ContinuousLinearMap.proj_apply] at hi
    linarith only [hi]
  have hn : (F ξ).n z = (F η).n z := by
    calc
      _ = _ := (Cone.split (hz ξ₀) ((F ξ).n z)).symm
      _ = _ := by rw [he₀,hx]; exact Cone.split (hz ξ₀) ((F η).n z)
  exact Prod.ext (recover_six (hz ξ) (hz η) hn fun i j hij => (hd i j hij).2.2) hn

#print axioms normal_of_metric
#print axioms geometry_same
#print axioms geometry_data
#print axioms geometry_six_iff

end ADM.Slice.Endpoint
