import TorusGravitonEscapeLimit

/-! # Uniform escape even for moving finite cutoffs and arbitrary phases -/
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

/-- Zero occupation outside S. All five shear modes are unrestricted. -/
def supported (S : Finset Site) : Set AllOcc :=
  {μ | ∀ i : Site, ∀ sign : Bool, (Sum.inr (i,sign) : AllMode) ∈ μ → i ∈ S}

def bounded (N : ℕ) : Set AllOcc := {μ | μ.card ≤ N}

theorem supported_subset (S : Finset Site) (h : S.card ≤ N) : supported S ⊆ few (5+2*N) := by
  let F : Finset AllMode := Finset.univ.image Sum.inl
  let G : Finset AllMode := (S ×ˢ (Finset.univ : Finset Bool)).image Sum.inr
  have hF : F.card ≤ 5 := by
    refine Finset.card_image_le.trans ?_
    simp
  have hG : G.card ≤ 2*N := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
    omega
  intro μ hμ
  have hs : μ.toFinset ⊆ F ∪ G := by
    rintro (j|⟨i,sign⟩) hj
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,sign),
      Finset.mem_product.mpr ⟨hμ i sign (Multiset.mem_toFinset.mp hj),Finset.mem_univ _⟩,rfl⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hF hG))

theorem bounded_subset (N : ℕ) : bounded N ⊆ few N :=
  fun μ hμ => (Multiset.toFinset_card_le μ).trans hμ

theorem phase_escape (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (N : ℕ) (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
      ‖project (few N) (z • state β ρ w h t)‖ < ε := by
  filter_upwards [escape w ρ hm N hd hε] with h hh t hδ ht z hz
  rw [map_smul,norm_smul,hz,one_mul]
  exact hh t hδ ht

theorem moving_sites (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (N : ℕ) (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ S : Finset Site, S.card ≤ N → ‖project (supported S) (z • state β ρ w h t)‖ < ε := by
  filter_upwards [phase_escape w ρ hm (5+2*N) hd hε] with h hh t hδ ht z hz S hS
  exact (project_mono (supported_subset S hS) _).trans_lt (hh t hδ ht z hz)

theorem finite_sites (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (S : Finset Site) (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
      ‖project (supported S) (z • state β ρ w h t)‖ < ε := by
  filter_upwards [moving_sites w ρ hm S.card hd hε] with h hh t hδ ht z hz
  exact hh t hδ ht z hz S le_rfl

theorem finite_particles (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (N : ℕ) (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
      ‖project (bounded N) (z • state β ρ w h t)‖ < ε := by
  filter_upwards [phase_escape w ρ hm N hd hε] with h hh t hδ ht z hz
  exact (project_mono (bounded_subset N) _).trans_lt (hh t hδ ht z hz)

#print axioms supported_subset
#print axioms bounded_subset
#print axioms phase_escape
#print axioms moving_sites
#print axioms finite_sites
#print axioms finite_particles

end ADM.Quantum.Osgood.Pair.Escape
