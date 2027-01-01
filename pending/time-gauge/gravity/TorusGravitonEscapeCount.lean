import TorusGravitonEscapeSource

/-! # A simultaneous mass bound for all sparse inputs -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 700000
variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

theorem source_card (N : ℕ) (S : Finset Site) (μ : AllOcc) :
    (S.filter fun i => μ ∈ source N i).card ≤ N+2 := by
  by_cases h : μ ∈ few (N+2)
  · have hinj : Function.Injective left := by
      intro i j e
      exact congrArg Prod.fst (Sum.inr.inj e)
    have hs : ((S.filter fun i => μ ∈ source N i).image left) ⊆ μ.toFinset := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact Multiset.mem_toFinset.mpr (Finset.mem_filter.mp hi).2.2
    rw [← Finset.card_image_of_injective _ hinj]
    exact (Finset.card_le_card hs).trans h
  · simp [source,h]

theorem source_point (N : ℕ) (S : Finset Site) (x : ↥neutral) (μ : AllOcc) :
    ∑ i ∈ S, ‖(project (source N i) x).val μ‖ ^ 2 ≤ ((N:ℝ)+2) * ‖x.val μ‖ ^ 2 := by
  have he (i : Site) : ‖(project (source N i) x).val μ‖ ^ 2 =
      if μ ∈ source N i then ‖x.val μ‖ ^ 2 else 0 := by
    rw [project_apply]
    split <;> simp
  simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast source_card N S μ) (sq_nonneg _)

theorem source_mass (N : ℕ) (S : Finset Site) (x : ↥neutral) :
    ∑ i ∈ S, ‖project (source N i) x‖ ^ 2 ≤ ((N:ℝ)+2) * ‖x‖ ^ 2 := by
  have h : HasSum (fun μ => ∑ i ∈ S, ‖(project (source N i) x).val μ‖ ^ 2)
      (∑ i ∈ S, ‖project (source N i) x‖ ^ 2) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (hasSum_zero (α:=ℝ) (β:=AllOcc))
    | @insert i S hi ih =>
      simpa only [Finset.sum_insert hi] using (mass_sum (project (source N i) x)).add ih
  exact hasSum_le (source_point N S x) h ((mass_sum x).mul_left _)

theorem sparse_bound (N : ℕ) (S : Finset Site) (hx : ‖x‖ = 1) (hb : 0 < b) (hε : 0 < ε)
    (hS : ((N:ℝ)+2) < (S.card:ℝ) * (b*ε/2)^2)
    (h : ∀ i ∈ S, ∃ M : ℕ, ∃ z : ℂ, b ≤ ‖z‖ ∧ ‖down i M x - z • x‖ ≤ b*ε/2) :
    ‖project (few N) x‖ < ε := by
  by_contra! hbad
  have h₀ : ∀ i ∈ S, (b*ε/2)^2 ≤ ‖project (source N i) x‖^2 := by
    intro i hi
    obtain ⟨M,z,hz,hd⟩ := h i hi
    have hf := (mul_le_mul hz hbad hε.le (norm_nonneg _)).trans (sparse_test N i M x z)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hf,hd]) 2
  have he := (Finset.sum_le_sum h₀).trans (source_mass N S x)
  rw [Finset.sum_const,nsmul_eq_mul,hx,one_pow,mul_one] at he
  exact (not_lt.mpr he) hS

#print axioms source_card
#print axioms source_point
#print axioms source_mass
#print axioms sparse_bound

end ADM.Quantum.Osgood.Pair.Escape
