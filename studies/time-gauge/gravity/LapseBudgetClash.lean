import LapseBudgetAdjacent

/-! # Obstruction to a spatial response at the critical weighted bound -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s : Array 3 E} {f : Mode → ℝ}
variable {S : Type} [CommRing S] {w : Waves 3 S} {t : Study S E}
variable {g : Mode → ℝ} {out : S → S → E}

theorem clash {R : ℝ} (hm : (t.table w).Mass 0) (hb : 0 < b)
    (hc : (t.table w).Contact b) (hR : t.Bounded w R) (hl : t.Local w)
    (ha : 0 ≤ A) (hs : 0 ≤ C)
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (hf' : Summable f) (hg' : Summable g)
    (ho : VectorGrowth w out A f) (hd : Discrepancy t w out C g) : False := by
  let F k := 4*(f k+g k+adjacent t w k)
  have hF (k) : 0 ≤ F k := mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg (hf k) (hg k)) (adjacent_pos _ _ _))
  let B := 36*R^2 + 4*(A+C)
  have hB : 36*R^2 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB' : 4*(A+C) ≤ B := le_add_of_nonneg_left (by positivity)
  have hp : 0 ≤ B := le_trans (by positivity) hB
  apply obstruction hm hb hc (f:=F) (A:=B)
  refine ⟨hp,hF,((hf'.add hg').add (adjacent_sum hm)).mul_left 4,?_,?_,?_⟩
  · intro k
    refine le_trans ?_ (le_add_of_nonneg_right (hF k))
    rw [mul_comm B]
    exact mul_le_mul (weight_cost (height_one k)) ((Study.back_bound hR k).trans hB)
      (power_nonneg _) (cost_pos (height_pos k)).le
  · intro k i
    have he : weight (height k)*height k^2 ≤ cost (height k) := by
      have hr := height_one k
      have hp' := height_pos k
      unfold weight cost
      field_simp
      exact hr
    refine le_trans ?_ (le_add_of_nonneg_right (hF k))
    rw [mul_comm B]
    exact mul_le_mul he ((Study.defect_bound hl hR k i).trans hB)
      (add_nonneg (power_nonneg _) (power_nonneg _)) (cost_pos (height_pos k)).le
  intro k i
  exact (edge_sum ho hd k i).trans (add_le_add
    (mul_le_mul_of_nonneg_right hB' (cost_pos (height_pos k)).le) le_rfl)
#print axioms clash

end ADM.LapseShell.Budget
