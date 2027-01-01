import TorusGravitonEscapeMask

/-! # Deleting one pair can remove at most two distinct active modes -/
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

/-- Arbitrary multiplicities and arbitrarily high momenta are admitted. -/
def few (N : ℕ) : Set AllOcc := {μ | μ.toFinset.card ≤ N}

/-- An overestimate of the occupations which can feed the sparse output. -/
def source (N : ℕ) (i : Site) : Set AllOcc := {μ | μ ∈ few (N+2) ∧ left i ∈ μ}

theorem seated_source {r : AllOcc} {n : ℕ}
    (h : seated (left i) (right i) n n r ∈ few N) :
    seated (left i) (right i) (n+1) (n+1) r ∈ source N i := by
  refine ⟨?_,?_⟩
  · let F := (seated (left i) (right i) n n r).toFinset
    have hF : F.card ≤ N := h
    have hs : (seated (left i) (right i) (n+1) (n+1) r).toFinset ⊆
        insert (left i) (insert (right i) F) := by
      intro p hp
      simp only [Multiset.mem_toFinset,seated,Multiset.mem_add,Multiset.mem_replicate] at hp
      rcases hp with hp|hp|hp
      · exact Finset.mem_insert.mpr (Or.inl hp.2)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hp.2))
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      simp [F,seated,hp]
    have h₁ := Finset.card_insert_le (right i) F
    have h₂ := Finset.card_insert_le (left i) (insert (right i) F)
    exact (Finset.card_le_card hs).trans (by omega)
  · simp [seated,Multiset.mem_replicate]

theorem unit_source (N : ℕ) (i : Site) (n : ℕ) (x : ↥neutral) :
    project (few N) (restricted i n (n+1) x) =
    project (few N) (restricted i n (n+1) (project (source N i) x)) := by
  refine Subtype.ext (lp.ext (funext fun μ => ?_))
  obtain ⟨a,b,r,hl,hr,rfl⟩ := seated_cover (left i) (right i) μ
  rw [project_apply,project_apply,restricted_apply,restricted_apply,E_coord hl hr,E_coord hl hr]
  by_cases h : a = n ∧ b = n
  · obtain ⟨rfl,rfl⟩ := h
    split
    · next hμ => rw [project_apply,if_pos (seated_source hμ)]
    · rfl
  rw [if_neg h,if_neg h]

theorem down_source (N : ℕ) (i : Site) (M : ℕ) (x : ↥neutral) :
    project (few N) (down i M x) =
    project (few N) (down i M (project (source N i) x)) := by
  simp only [down,ContinuousLinearMap.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun n _ => unit_source N i n x

theorem down_sparse (N : ℕ) (i : Site) (M : ℕ) (x : ↥neutral) :
    ‖project (few N) (down i M x)‖ ≤ ‖project (source N i) x‖ := by
  rw [down_source]
  exact (project_le _ _).trans (((down i M).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (down_norm _ _)))

theorem sparse_test (N : ℕ) (i : Site) (M : ℕ) (x : ↥neutral) (z : ℂ) :
    ‖z‖ * ‖project (few N) x‖ ≤ ‖down i M x - z • x‖ + ‖project (source N i) x‖ := by
  have h₁ := project_le (few N) (down i M x - z • x)
  rw [map_sub,map_smul,norm_sub_rev] at h₁
  rw [← norm_smul]
  exact (norm_le_norm_sub_add _ (project (few N) (down i M x))).trans
    (add_le_add h₁ (down_sparse _ _ _ _))

#print axioms seated_source
#print axioms unit_source
#print axioms down_source
#print axioms down_sparse
#print axioms sparse_test

end ADM.Quantum.Osgood.Pair.Escape
