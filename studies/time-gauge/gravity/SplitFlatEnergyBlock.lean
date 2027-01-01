import SplitFlatEnergySparse

/-! # Mass and support estimates for sums of Wick words -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

variable {k r : ℕ} {x y : Cell n} {P Q : Chart n Slot}

/-- Zero coefficients are ignored in all support hypotheses. -/
theorem block_gram_zero {J L : List (Addr n Slot) → Prop}
    (hp : P.On J) (hq : Q.On L)
    (h : ∀ l m, J l → L m → Grid.gram ((Fock n).W l 1) ((Fock n).W m 1) = 0) :
    Grid.gram (P.wick (Fock n) 1) (Q.wick (Fock n) 1) = 0 := by
  rw [← Finite.realizes.inner]
  simp only [Block.wick, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, Finite.realizes.inner]
  refine sum_eq_zero fun i hi => ?_
  by_cases he : P.c i = 0
  · simp [he]
  refine sum_eq_zero fun j hj => ?_
  by_cases hf : Q.c j = 0
  · simp [hf]
  rw [h _ _ (hp i hi he) (hq j hj hf)]
  simp

theorem block_gram_degree {m : ℕ} (hk : k ≠ m) (hp : P.On (fun l => l.length = k))
    (hq : Q.On (fun l => l.length = m)) :
    Grid.gram (P.wick (Fock n) 1) (Q.wick (Fock n) 1) = 0 :=
  block_gram_zero hp hq fun l s hl hs => word_gram_degree l s (by rw [hl, hs]; exact hk)

/-- No overlap with the doubled periodic ball forces exact vacuum orthogonality. -/
theorem block_gram_far (he : y ∉ Cost.ball (r+r) x) (hn : P.On (fun l => l ≠ []))
    (hp : P.On (fun l => ∀ a ∈ l, Within r x a.1))
    (hq : Q.On (fun l => ∀ a ∈ l, Within r y a.1)) :
    Grid.gram (P.wick (Fock n) 1) (Q.wick (Fock n) 1) = 0 := by
  have hu : P.On (fun l => l ≠ [] ∧ ∀ a ∈ l, Within r x a.1) :=
    fun i hi h => ⟨hn i hi h, hp i hi h⟩
  refine block_gram_zero hu hq fun l m hl hm => word_gram_separate l m hl.1 ?_
  intro a ha b hb eq
  have h := hl.2 a ha
  rw [eq] at h
  exact he (Cost.mem_ball.mpr (h.add (hm b hb).symm))

theorem block_norm_mass (P : Chart n Slot) (hk : P.On (fun l => l.length = k)) :
    ‖Finite.embed (P.wick (Fock n) 1)‖ ≤
      Real.sqrt (k.factorial : ℝ) * Real.sqrt (count n)^k * Cost.mass P := by
  simp only [Block.wick, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Cost.mass, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i hi => ?_
  by_cases hc : P.c i = 0
  · simp [hc]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm _ |P.c i|]
  have h := word_norm (P.w i)
  rw [hk i hi hc] at h
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

#print axioms block_gram_zero
#print axioms block_gram_degree
#print axioms block_gram_far
#print axioms block_norm_mass

end ADM.Split.FlatPair
