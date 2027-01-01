import SplitFlatEnergyBlock

/-! # Uniform upper bound for the coherent sum of localized Wick blocks -/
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

variable {k r : ℕ} {b : ℝ}

def energyConst (r k : ℕ) : ℝ :=
  Real.sqrt (((↑((4*r+1)^3 : ℕ)) : ℝ) * (k.factorial : ℝ))

theorem energyConst_pos (r k : ℕ) : 0 < energyConst r k := by
  unfold energyConst
  positivity

/-- The site vectors can come from different positive word lengths, provided
the same pointwise norm bound holds and their supports are local. -/
theorem block_sum_sparse (P : Cell n → Chart n Slot)
    (hb : ∀ x, ‖Finite.embed ((P x).wick (Fock n) 1)‖ ≤ b)
    (hp : ∀ x, (P x).On (fun l => l ≠ []))
    (hs : ∀ x, (P x).On (fun l => ∀ a ∈ l, Cost.Within r x a.1)) :
    ‖Finite.embed (∑ x, (P x).wick (Fock n) 1)‖ ≤
      Real.sqrt ((↑((4*r+1)^3 : ℕ)) : ℝ) * Real.sqrt (count n) * b := by
  refine sparse_sum_norm _ (Cost.ball (r+r)) (fun x => ?_)
    (fun x y he => block_gram_far he (hp x) (hs x) (hs y)) hb
  exact (Cost.card_ball _ _).trans_eq (by rw [show 2*(r+r)+1 = 4*r+1 by omega])

/-- A uniform mass estimate suffices at each positive homogeneous degree.
The sum is unnormalized and the grid size is arbitrary. -/
theorem block_sum_norm (hk : 0 < k) (P : Cell n → Chart n Slot)
    (hm : ∀ x, Cost.mass (P x) ≤ b)
    (hl : ∀ x, (P x).On (fun l => l.length = k))
    (hs : ∀ x, (P x).On (fun l => ∀ a ∈ l, Cost.Within r x a.1)) :
    ‖Finite.embed (∑ x, (P x).wick (Fock n) 1)‖ ≤
      energyConst r k * Real.sqrt (count n) * (Real.sqrt (count n))^k * b := by
  have h (x : Cell n) : ‖Finite.embed ((P x).wick (Fock n) 1)‖ ≤
      Real.sqrt (k.factorial : ℝ) * Real.sqrt (count n)^k * b :=
    (block_norm_mass (P x) (hl x)).trans (mul_le_mul_of_nonneg_left (hm x) (by positivity))
  have e (x : Cell n) : (P x).On (fun l => l ≠ []) :=
    (hl x).mono fun l h => List.ne_nil_of_length_pos (h.symm ▸ hk)
  apply (block_sum_sparse P h e hs).trans_eq
  rw [energyConst, Real.sqrt_mul (by positivity)]
  ring

theorem block_sum_local (hk : 0 < k) (P : Cell n → Chart n Slot)
    (hm : ∀ x, Cost.mass (P x) ≤ b)
    (hl : ∀ x, (P x).On (fun l => l.length = k))
    (hs : ∀ x, (P x).On (Cost.localWords x)) :
    ‖Finite.embed (∑ x, (P x).wick (Fock n) 1)‖ ≤
      energyConst 2 k * Real.sqrt (count n) * (Real.sqrt (count n))^k * b :=
  block_sum_norm hk P hm hl hs

#print axioms energyConst
#print axioms energyConst_pos
#print axioms block_sum_sparse
#print axioms block_sum_norm
#print axioms block_sum_local

end ADM.Split.FlatPair
