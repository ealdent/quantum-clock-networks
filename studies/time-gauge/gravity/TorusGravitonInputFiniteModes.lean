import TorusGravitonVacuum
import TorusOccupationBounds
import TorusBoundaryFinite

/-! # Finite inputs have bounded number and a vacuum pair table at every unused site -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site idx)
open AntiWick.Infinite (AllMode AllOcc Space neutral analyze law)
open AntiWick.Infinite.Occupation (TotalBound ModeBound)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas weaken weakCoord)
open TorusAtlas.Clip (Window Slots data)
open TorusAtlas.Clip.Boundary (particles)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (coefficient envelope envelope_pos site)
open Noise
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000
variable {s c a d m B : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {x : ↥neutral} {F : Labels → Slots}

theorem finite_totalBound (hx : x ∈ particles) : ∃ B : ℝ, 0 ≤ B ∧ TotalBound x.val B := by
  obtain ⟨S,hS⟩ := hx
  let f (μ : AllOcc) := (μ.card : ℝ) * ‖x.val μ‖^2
  have hq (μ : AllOcc) (h : μ ∉ S) : f μ = 0 := by simp [f,hS μ h]
  exact ⟨∑ μ ∈ S, f μ, Finset.sum_nonneg (fun _ _ => by unfold f; positivity),
    TotalBound.of_hasSum (hasSum_sum_of_ne_finset_zero hq)⟩

private def modeRate : AllMode → ℝ
  | .inl _ => 0
  | .inr (i,_) => siteFreq i

theorem finite_unused (hx : x ∈ particles) :
    ∃ R ≥ (0:ℝ), ∀ i : Site, R < siteFreq i → E i 0 0 x.val = x.val := by
  obtain ⟨S,hS⟩ := hx
  let U := S.biUnion (fun μ => μ.toFinset)
  obtain ⟨b,hb⟩ := (U.finite_toSet.image modeRate).bddAbove
  refine ⟨max 0 b,le_max_left _ _,?_⟩
  intro i hi
  have he : AntiWick.project S x.val = x.val := by
    refine lp.ext (funext fun μ => ?_)
    rw [AntiWick.project_coeff]
    split
    · rfl
    · next hn => exact (hS μ hn).symm
  rw [← he,AntiWick.project_apply,map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have ht (j : AllMode) (hj : modeRate j = siteFreq i) : j ∉ μ := by
    intro he'
    have hu : j ∈ U := Finset.mem_biUnion.mpr ⟨μ,hμ,Multiset.mem_toFinset.mpr he'⟩
    exact hi.not_ge ((hb (show siteFreq i ∈ modeRate '' (U : Set AllMode) from ⟨j,hu,hj⟩)).trans
      (le_max_right _ _))
  have hm := E_basis (ht (left i) rfl) (ht (right i) rfl) 0 0 0 0
  simp [seated] at hm
  rw [map_smul,hm]

theorem finite_table (hx : x ∈ particles) :
    ∃ R ≥ (0:ℝ), ∀ i : Site, R < siteFreq i → ∀ n m : ℕ,
      unitEntry i x.val n m = if n = 0 ∧ m = 0 then ((‖x‖^2 : ℝ):ℂ) else 0 := by
  obtain ⟨R,hR,h⟩ := finite_unused hx
  refine ⟨R,hR,fun i hi n m => ?_⟩
  have he : unitEntry i x.val n m = ⟪x.val, (E i 0 0 * (E i n m * E i 0 0)) x.val⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,h i hi,
      ← ContinuousLinearMap.adjoint_inner_left,E_adjoint,h i hi]
    rfl
  rw [he,E_mul]
  by_cases hm : m = 0
  · rw [if_pos hm,E_mul]
    by_cases hn : n = 0
    · subst n
      subst m
      rw [if_pos rfl,h i hi,if_pos ⟨rfl,rfl⟩,inner_self_eq_norm_sq_to_K]
      simp
    simp [Ne.symm hn,hn]
  simp [hm]

theorem finite_empty (hx : x ∈ particles) :
    ∃ R ≥ (0:ℝ), ∀ i : Site, R < siteFreq i → unitEntry i x.val 0 0 = ((‖x‖^2 : ℝ):ℂ) := by
  obtain ⟨R,hR,h⟩ := finite_table hx
  exact ⟨R,hR,fun i hi => (h i hi 0 0).trans (if_pos ⟨rfl,rfl⟩)⟩

#print axioms finite_totalBound
#print axioms finite_unused
#print axioms finite_table
#print axioms finite_empty

end ADM.Quantum.Osgood.Pair
