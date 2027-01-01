import SplitCoherentBase

/-! # A single weighted left contraction against a metric word -/
noncomputable section
namespace ADM.Split.FlatPair.Coherent
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

private theorem gram_left (P : Chart n Slot) (v : Repeat.State) :
    Grid.gram (P.wick (Fock n) 1) v =
      ∑ i ∈ P.terms, (P.c i : ℂ) * Grid.gram ((Fock n).W (P.w i) 1) v := by
  rw [← Grid.gram_symm, Block.wick, Wave.gram_sum, map_sum]
  simp only [map_mul, Complex.conj_ofReal, Grid.gram_symm]

/-- The momentum branch of the covariance does not enter this pairing. -/
theorem probe_covariance (z : Raw n) (hz : ∀ a, z a ≠ 0 → a.2.2 = false)
    (b : Addr n Slot) (hb : b.2.2 = false) :
    ∑ a, (z a : ℂ) * (Fock n).C a b = (z b : ℂ) * ((count n/2 : ℝ) : ℂ) := by
  have hr : ((Wave.Cube.frame (n+1)).t : ℂ)^2 = ((count n / 2 : ℝ) : ℂ) := by
    change (Wave.Cube.siteScale (n+1) : ℂ)^2 = _
    rw [← Complex.ofReal_pow, Wave.Cube.siteScale_sq, count]
  rw [sum_eq_single_of_mem b (mem_univ _)]
  · simp only [Fock, W.system, Wave.Frame.family_C, Grid.C, and_self, if_true, hb, hr]
  intro a _ he
  by_cases ha : z a = 0
  · rw [ha, Complex.ofReal_zero, zero_mul]
  have hn : ¬ (a.1 = b.1 ∧ a.2.1 = b.2.1) := fun h =>
    he (Prod.ext h.1 (Prod.ext h.2 ((hz a ha).trans hb.symm)))
  rw [Fock, W.system, Wave.Frame.family_C, Grid.C, if_neg hn, mul_zero]

private theorem commute_slots {ι α : Type} (l : List ι) (s : Finset α)
    (f : α → ι → List ι → ℂ) :
    ∑ i ∈ s, slots l (f i) = slots l (fun b r => ∑ i ∈ s, f i b r) := by
  simp only [slots_index]
  rw [sum_comm]

/-- Every occurrence on the right contributes, even at repeated labels.
The remaining left polynomial is arbitrary. -/
theorem probe_step (z : Raw n) (hz : ∀ a, z a ≠ 0 → a.2.2 = false)
    (P : Chart n Slot) (m : List (Addr n Slot)) (hm : cold m) :
    Grid.gram (((linear z).prod P).wick (Fock n) 1) ((Fock n).W m 1) =
      slots m (fun b s => (z b : ℂ) * ((count n/2 : ℝ) : ℂ) *
        Grid.gram (P.wick (Fock n) 1) ((Fock n).W s 1)) := by
  simp only [gram_left, linear, Block.prod, List.singleton_append, word_gram_step,
    ← slots_mul_left]
  rw [commute_slots]
  apply slots_congr
  intro b s hs
  rw [sum_product, ← probe_covariance z hz b (hm b (cut_info hs).1), Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul]
  ring

#print axioms probe_covariance
#print axioms probe_step

end ADM.Split.FlatPair.Coherent
