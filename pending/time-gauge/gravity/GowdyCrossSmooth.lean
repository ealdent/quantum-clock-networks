import GowdyCrossSmoothSpatial
import GowdyCrossSmoothJoint
import GowdyCrossForce

/-! # C¹ propagation for the characteristic Gowdy system on positive times -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter Set Real
open scoped Topology
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

variable {u : Bundle} {l r s : ℝ} {f : Profile}

theorem strip_smooth (lin : LinearExistence) (stab : Stability)
    (hl : 0 < l) (hs : s ∈ Icc l r) (hu : Solves u l r) (hi : Starts u s f)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hp : Initial f) (i : Face) (p : ℝ × ℝ)
    (ht : p.1 ∈ Ioo l r) : ContDiffAt ℝ 1 (u i) p := by
  obtain ⟨v,hv,_,_,hder⟩ := spatial_strip lin stab hl hs hu hi hf hp
  have hsub : Ioo l r ×ˢ (univ : Set ℝ) ⊆ Icc l r ×ˢ univ :=
    Set.prod_mono Ioo_subset_Icc_self (Subset.refl _)
  apply characteristic_smooth (speed i.1)
    (((hu.strip.source hl).cont i).mono hsub) ((hv.cont i).mono hsub) _ _ p ht
  · intro t x h
    exact (hu.along i t x (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
  exact fun t x h => hder i t x (Ioo_subset_Icc_self h)

theorem global_smooth (lin : LinearExistence) (stab : Stability) (hu : Global u)
    (hi : Starts u s f) (hs : 0 < s) (hf : ∀ i, ContDiff ℝ 1 (f i)) (hp : Initial f) :
    ∀ i, Smooth1 (u i) := by
  intro i p h
  let a := min s (p.1/2)
  let b := max s (p.1+1)
  have ha : 0 < a := lt_min hs (half_pos h)
  have hs' : s ∈ Icc a b := ⟨min_le_left _ _,le_max_left _ _⟩
  have ht : p.1 ∈ Ioo a b := ⟨(min_le_right _ _).trans_lt (half_lt_self h),
    (lt_add_one _).trans_le (le_max_right _ _)⟩
  exact strip_smooth lin stab ha hs' (hu a b ha (hs'.1.trans hs'.2)) hi hf hp i p ht

#print axioms strip_smooth
#print axioms global_smooth

end ADM.Gowdy.Cross.Char
