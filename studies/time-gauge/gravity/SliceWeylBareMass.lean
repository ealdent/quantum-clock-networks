import TorusGravitonStrong
import TorusGravitonEscapeSectors

/-! # Total initial pair defects are bounded by the mean particle count -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bare
open Set Filter ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.LatticeCharge (Site)
open ADM.Quantum.Osgood (siteFreq siteFreq_pos clockU atPlanck)
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.Osgood.Pair.Sample (Hilbert)
open ADM.Quantum.Osgood.Pair.Escape (few bounded project project_le project_apply
  project_inner project_idem project_mono mass_sum source source_mass sparse_test)
open ADM.Quantum.AntiWick.Infinite (AllMode AllOcc)
open ADM.Quantum.AntiWick.Infinite.Occupation (ParticleCap ModeBound TotalBound)
open scoped Topology InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
variable {x y : Hilbert} {s c a h t δ ε B M b r : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {n N L R : ℕ} {i : Site} {S : Finset Site}

def touched (i : Site) : Set AllOcc := {μ | left i ∈ μ ∨ right i ∈ μ}

theorem touched_card (S : Finset Site) (μ : AllOcc) :
    (S.filter fun i => μ ∈ touched i).card ≤ μ.toFinset.card := by
  let pick (i : Site) : AllMode := .inr (i,decide (left i ∈ μ))
  have hi : Function.Injective pick := by
    intro i j h
    exact congrArg Prod.fst (Sum.inr.inj h)
  have hs : ((S.filter fun i => μ ∈ touched i).image pick) ⊆ μ.toFinset := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hm : left i ∈ μ ∨ right i ∈ μ := (Finset.mem_filter.mp hi).2
    apply Multiset.mem_toFinset.mpr
    by_cases hl : left i ∈ μ
    · simpa only [pick,decide_eq_true hl] using hl
    · simpa only [pick,decide_eq_false hl] using hm.resolve_left hl
  rw [← Finset.card_image_of_injective _ hi]
  exact Finset.card_le_card hs

theorem touched_project (i : Site) (x : Hilbert) :
    x.val - E i 0 0 x.val = (project (touched i) x).val := by
  apply lp.ext
  funext μ
  obtain ⟨a,b,r,hl,hr,rfl⟩ := seated_cover (left i) (right i) μ
  rw [lp.coeFn_sub,Pi.sub_apply,E_coord hl hr,project_apply]
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := hab
    simp [seated,touched,hl,hr]
  have ha : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp hab
  rw [if_neg hab,sub_zero,if_pos]
  rcases ha with ha|hb
  · exact Or.inl (by simp [seated,Multiset.mem_replicate,ha])
  · exact Or.inr (by simp [seated,Multiset.mem_replicate,hb])

theorem defect_eq (i : Site) (hx : ‖x‖ = 1) :
    ‖unitEntry i x.val 0 0 - 1‖ = ‖project (touched i) x‖^2 := by
  have he : ⟪x.val,x.val⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,show ‖x.val‖ = 1 from hx]; simp
  rw [norm_sub_rev,← he,unitEntry,← inner_sub_right,touched_project]
  change ‖⟪x,project (touched i) x⟫_ℂ‖ = _
  have h := project_inner (touched i) x (project (touched i) x)
  rw [project_idem] at h
  rw [← h,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]

theorem defect_sum (S : Finset Site) (x : Hilbert) :
    HasSum (fun μ : AllOcc => ∑ i ∈ S, ‖(project (touched i) x).val μ‖^2)
      (∑ i ∈ S, ‖project (touched i) x‖^2) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (hasSum_zero (α:=ℝ) (β:=AllOcc))
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using (mass_sum (project (touched i) x)).add ih

theorem defects (S : Finset Site) (hx : ‖x‖ = 1) (hb : TotalBound x.val B) :
    (∑ i ∈ S, ‖unitEntry i x.val 0 0 - 1‖) ≤ B := by
  simp_rw [defect_eq _ hx]
  apply le_of_tendsto (defect_sum S x)
  refine Eventually.of_forall fun T => (Finset.sum_le_sum ?_).trans (hb T)
  intro μ _
  have he (i : Site) : ‖(project (touched i) x).val μ‖^2 =
      if μ ∈ touched i then ‖x.val μ‖^2 else 0 := by
    rw [project_apply]
    split <;> simp
  simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((touched_card S μ).trans (Multiset.toFinset_card_le μ))) (sq_nonneg _)

#print axioms touched_card
#print axioms defect_eq
#print axioms defects
end ADM.Slice.Tidal.Fock.Bare
