import SplitPackCover

/-! # Counting tuples at fixed isolation level -/
noncomputable section
namespace ADM.Split.Pack
open SplitLimit Cost Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {k n : ℕ}

/-- Every coordinate can be selected independently from this union of balls. -/
def choices {D : Finset (Fin k)} (y : D → Site n) : Finset (Site n) :=
  univ.biUnion (fun i => ball 8 (y i))

theorem choices_card {D : Finset (Fin k)} (y : D → Site n) :
    (choices y).card ≤ (k+1) * 17^3 := by
  have h : D.card ≤ k := by simpa using card_le_univ D
  apply (card_biUnion_le_card_mul _ _ (17^3) (fun i _ => card_ball 8 (y i))).trans
  rw [card_univ,Fintype.card_coe]
  exact Nat.mul_le_mul_right _ (h.trans k.le_succ)

/-- Overcount by choosing the centers first. The resulting coordinate choices
may even ignore the values already prescribed at the selected indices. -/
def covered (n : ℕ) (D : Finset (Fin k)) : Finset (Fin k → Site n) :=
  univ.biUnion (fun y : D → Site n => Fintype.piFinset (fun _i : Fin k => choices y))

theorem covered_card (D : Finset (Fin k)) :
    ((covered n D).card : ℝ) ≤ (count n)^D.card * (((k:ℝ)+1)*17^3)^k := by
  have h : (covered n D).card ≤ (Fintype.card (Site n))^D.card * ((k+1) * 17^3)^k := by
    apply (card_biUnion_le_card_mul _ _ (((k+1) * 17^3)^k) ?_).trans
    · rw [card_univ,Fintype.card_fun,Fintype.card_coe]
    intro y _
    rw [Fintype.card_piFinset]
    simp only [prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left (choices_card y) k
  rw [←card_site]
  exact_mod_cast h

theorem sqrt_count_ge_one (n : ℕ) : 1 ≤ Real.sqrt (count n) := by
  apply Real.one_le_sqrt.mpr
  unfold count
  apply one_le_pow₀
  exact_mod_cast Nat.succ_pos n

theorem covered_bound {s : ℕ} {D : Finset (Fin k)} (h : 2 * D.card ≤ k+s) :
    ((covered n D).card : ℝ) ≤ (((k:ℝ)+1)*17^3)^k * (Real.sqrt (count n))^(k+s) := by
  apply (covered_card D).trans
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (Real.sqrt (count n))^(2*D.card) := by
      rw [pow_mul,Real.sq_sqrt (count_pos n).le]
    _ ≤ _ := pow_le_pow_right₀ (sqrt_count_ge_one n) h

theorem count_level (k : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ n s : ℕ,
    ((univ.filter fun x : Fin k → Site n => (isolates x).card = s).card : ℝ) ≤
      B * (Real.sqrt (count n))^(k+s) := by
  refine ⟨2^k * (((k:ℝ)+1)*17^3)^k,by positivity,fun n s => ?_⟩
  let Ds := (univ : Finset (Fin k)).powerset.filter fun D => 2 * D.card ≤ k+s
  have hD : Ds.card ≤ 2^k := by
    exact (card_filter_le _ _).trans_eq (by rw [card_powerset,card_univ,Fintype.card_fin])
  have hcov : (univ.filter fun x : Fin k → Site n => (isolates x).card = s) ⊆
      Ds.biUnion (covered n) := by
    intro x hx
    obtain ⟨D,hd,hD'⟩ := cover_exists x
    rw [(mem_filter.mp hx).2] at hd
    refine mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ D),hd⟩,?_⟩
    refine mem_biUnion.mpr ⟨(fun i : D => x i),mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro l
    obtain ⟨i,hi,hl⟩ := hD' l
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,hl⟩
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hcov).trans card_biUnion_le)
  rw [Nat.cast_sum] at h₁
  apply h₁.trans
  calc
    _ ≤ ∑ _D ∈ Ds, (((k:ℝ)+1)*17^3)^k * (Real.sqrt (count n))^(k+s) :=
      sum_le_sum fun _ h => covered_bound (mem_filter.mp h).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by positivity)

#print axioms choices_card
#print axioms covered_card
#print axioms sqrt_count_ge_one
#print axioms covered_bound
#print axioms count_level
end ADM.Split.Pack
