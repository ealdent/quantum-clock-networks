import ModularTime.AreaOrbitEqual

/-! One occupation table suffices at every paired mark. This is
stronger than matching average allowances for each proposed clock. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Finset Real
set_option maxHeartbeats 990000
variable {I J : Type*} [Fintype J] {A B : I → J → Cov}

omit [Fintype J] in
theorem common_levels (ha : ∀ i j, (A i j).ground) (hb : ∀ i j, (B i j).ground)
    (e : J → ℝ) :
    (∃ V : I → J → Cov, ∀ i j, (V i j).ground ∧ (A i j).loss (V i j) = e j ∧
      (B i j).loss (V i j) = e j) ↔ ∀ i j, (A i j).price (B i j) ≤ e j := by
  constructor
  · rintro ⟨V,hV⟩ i j
    exact (common_circle (ha i j) (hb i j)).mp ⟨V i j,hV i j⟩
  intro h
  have he (i : I) (j : J) := (common_circle (ha i j) (hb i j)).mpr (h i j)
  choose V hv using he
  exact ⟨V,hv⟩

/-- The pure radial occupation law has geometric ratio e/(e+4).
At the level of product probabilities, the entire table agrees. -/
def joint_levels (a : J → ℝ) (n : J → ℕ) :=
  ∏ j, (4/(a j+4))*(a j/(a j+4))^(n j)

theorem stationary_levels (ha : ∀ i j, (A i j).ground) (hb : ∀ i j, (B i j).ground)
    {e w : J → ℝ} {E : ℝ} (he : ∑ j, w j*e j ≤ E)
    (h : ∀ i j, (A i j).loss (B i j) ≤ 4*e j) :
    ∃ V : I → J → Cov, (∀ i j, (V i j).ground) ∧
      ∀ i, ∑ j, w j * (A i j).loss (V i j) ≤ E ∧
        ∑ j, w j * (B i j).loss (V i j) ≤ E ∧
        ∀ n, joint_levels (fun j => (A i j).loss (V i j)) n = joint_levels e n ∧
          joint_levels (fun j => (B i j).loss (V i j)) n = joint_levels e n := by
  have hp (i : I) (j : J) : (A i j).price (B i j) ≤ e j := by
    linarith only [h i j,price_eq (ha i j) (hb i j),sq_nonneg ((A i j).price (B i j))]
  obtain ⟨V,hV⟩ := (common_levels ha hb e).mpr hp
  refine ⟨V,fun i j => (hV i j).1,fun i => ?_⟩
  have h1 (j : J) := (hV i j).2.1
  have h2 (j : J) := (hV i j).2.2
  simp only [h1,h2,he,and_self,forall_const]

end ModularTime.Gowdy.Cov
