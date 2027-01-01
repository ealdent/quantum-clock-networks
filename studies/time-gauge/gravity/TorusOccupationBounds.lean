import TorusOccupationMoment

/-! # Occupation bounds for the countable torus modes -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Occupation
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

/-- Every finite part of the nonnegative mean at mode i is bounded by N.
This formulation rules out divergent means even though a real `tsum`
would take the value zero there. -/
def ModeBound (x : Space) (i : AllMode) (N : ℝ) : Prop :=
  ∀ s : Finset AllOcc, ∑ μ ∈ s, (μ.count i : ℝ) * ‖x μ‖^2 ≤ N

/-- The same bound for the total number of particles. -/
def TotalBound (x : Space) (N : ℝ) : Prop :=
  ∀ s : Finset AllOcc, ∑ μ ∈ s, (μ.card : ℝ) * ‖x μ‖^2 ≤ N

/-- A hard cap on occupied sectors permits infinite superpositions of
configurations of bounded particle number. -/
def ParticleCap (x : Space) (n : ℕ) : Prop := ∀ μ : AllOcc, x μ ≠ 0 → μ.card ≤ n

variable {x : Space} {i : AllMode} {N : ℝ} {n : ℕ}

theorem ModeBound.of_hasSum
    (hm : HasSum (fun μ : AllOcc => (μ.count i : ℝ) * ‖x μ‖^2) N) : ModeBound x i N :=
  fun s => (hm.summable.sum_le_tsum s (fun _ _ => by positivity)).trans_eq hm.tsum_eq

theorem TotalBound.of_hasSum
    (hm : HasSum (fun μ : AllOcc => (μ.card : ℝ) * ‖x μ‖^2) N) : TotalBound x N :=
  fun s => (hm.summable.sum_le_tsum s (fun _ _ => by positivity)).trans_eq hm.tsum_eq

theorem TotalBound.mode (hm : TotalBound x N) (i : AllMode) : ModeBound x i N := by
  intro s
  refine le_trans (Finset.sum_le_sum ?_) (hm s)
  exact fun μ _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Multiset.count_le_card i μ))
    (sq_nonneg _)

theorem ParticleCap.total (hc : ParticleCap x n) (hx : ‖x‖ = 1) : TotalBound x n := by
  intro s
  have hs := (fock_mass x).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
  rw [(fock_mass x).tsum_eq,hx,one_pow] at hs
  calc
    _ ≤ ∑ μ ∈ s, (n : ℝ) * ‖x μ‖^2 := by
      apply Finset.sum_le_sum
      intro μ _
      by_cases hz : x μ = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc μ hz)) (sq_nonneg _)
    _ ≤ n := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hs

theorem ModeBound.moment (hm : ModeBound x i N) :
    Integrable (fun z => ‖z i‖^2 * ‖analyze AllMode x z‖^2) (law AllMode) ∧
    (∫ z, ‖z i‖^2 * ‖analyze AllMode x z‖^2 ∂law AllMode) ≤ ‖x‖^2 + N := by
  have hs : Summable (fun μ : AllOcc => (μ.count i : ℝ) * ‖x μ‖^2) :=
    summable_of_sum_le (fun _ => by positivity) hm
  obtain ⟨hi,he⟩ := mode_moment hs.hasSum
  exact ⟨hi,he.trans_le (add_le_add_left (hs.tsum_le_of_sum_le hm) _)⟩

#print axioms ModeBound.moment
#print axioms TotalBound.mode
#print axioms ParticleCap.total

end ADM.Quantum.AntiWick.Infinite.Occupation
