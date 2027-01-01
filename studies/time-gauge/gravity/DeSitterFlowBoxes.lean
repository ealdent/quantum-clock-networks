import DeSitterFlowLattice

/-! # Lower bounds on finite boxes of modes

Already the first polarization in the positive octant forces a linearly
growing sum for squared amplitudes bounded below by a constant over k². -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

abbrev Box (n : ℕ) := Fin n × Fin n × Fin n

def box {n : ℕ} (p : Box n) : Label :=
  (⟨((p.1.val:ℤ)+1,(p.2.1.val:ℤ)+1,(p.2.2.val:ℤ)+1),fun h => by
    have e := congrArg Prod.fst h
    change (p.1.val:ℤ) + 1 = 0 at e
    omega⟩,0)

theorem box_injective (n : ℕ) : Function.Injective (box (n := n)) := by
  intro x y h
  have e := congrArg (fun m : Label => m.1.val) h
  simp only [box,Prod.mk.injEq,add_left_inj,Int.ofNat_inj] at e
  exact Prod.ext (Fin.ext e.1) (Prod.ext (Fin.ext e.2.1) (Fin.ext e.2.2))

theorem box_bound {n : ℕ} (p : Box n) : freq (box p) ^ 2 ≤ 3*(n:ℝ)^2 := by
  have h (a : Fin n) : ((a.val:ℝ)+1)^2 ≤ (n:ℝ)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast a.isLt) _
  rw [freq_sq]
  simp only [lengthSq,box,Int.cast_add,Int.cast_natCast,Int.cast_one]
  linarith [h p.1,h p.2.1,h p.2.2]

/-- A direct finite-cutoff lower bound with no cancellation hypothesis. -/
theorem box_sum (n : ℕ) (hn : 0 < n) :
    (n:ℝ)/3 ≤ ∑ p : Box n, 1 / freq (box p)^2 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  calc
    _ = ∑ _ : Box n, 1 / (3*(n:ℝ)^2) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp only [Box,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      field_simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p _
      exact one_div_le_one_div_of_le (pow_pos (freq_pos _) _) (box_bound p)

private theorem unbounded_boxes {f : Label → ℝ} (hnn : ∀ m, 0 ≤ f m)
    (hl : ∀ n : ℕ, 0 < n → (n:ℝ)/3 ≤ ∑ p : Box n, f (box p)) : ¬Summable f := by
  intro h
  obtain ⟨n,hn⟩ := exists_nat_gt (3 * ∑' m, f m)
  have hp : 0 < n := by
    have h₀ : 0 ≤ ∑' m, f m := tsum_nonneg hnn
    exact_mod_cast (by linarith : 0 < (n:ℝ))
  let e : Box n ↪ Label := ⟨box,box_injective n⟩
  have a := h.sum_le_tsum (Finset.univ.map e) (fun m _ => hnn m)
  rw [Finset.sum_map] at a
  have b := (hl n hp).trans a
  linarith

theorem second_diverges : ¬ Summable (fun m : Label => 1 / freq m ^ 2) :=
  unbounded_boxes (fun _ => by positivity) box_sum

theorem square_of_bound {M : ℝ → Step} {A : ℝ}
    (h : ∀ k : ℝ, 1 ≤ k → ‖(M k).beta‖ ≤ A / k^2) : Square M := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (fourth_sum.mul_left (A^2))
  intro m
  dsimp only
  have e := pow_le_pow_left₀ (norm_nonneg _) (h _ (freq_ge m)) 2
  rwa [div_pow,← pow_mul,show 2*2=4 from rfl,← mul_one_div] at e

theorem not_square_of_bound {M : ℝ → Step} {A : ℝ} (ha : 0 < A)
    (h : ∀ k : ℝ, 1 ≤ k → A / k ≤ ‖(M k).beta‖) : ¬ Square M := by
  intro e
  apply second_diverges
  unfold Square at e
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (e.div_const (A^2))
  intro m
  have u := freq_pos m
  have b := pow_le_pow_left₀ (by positivity) (h _ (freq_ge m)) 2
  rw [div_pow] at b
  rw [le_div_iff₀ (by positivity : 0 < A^2),one_div,inv_mul_eq_div]
  exact b

#print axioms box_sum
#print axioms second_diverges
#print axioms square_of_bound
#print axioms not_square_of_bound

end ADM.Quantum.HJ.Flow.DeSitter
