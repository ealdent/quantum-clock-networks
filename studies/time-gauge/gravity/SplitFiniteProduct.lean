import SplitFiniteReach

/-! # Exact compression under a total degree bound -/
noncomputable section
namespace ADM.SplitWick.FiniteCut
open ADM.Split Grid MvPolynomial Finset Filter
open Energy (Occ)
open Wave.Cube (Frequency)
open scoped Classical
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι β κ δ : Type} [Fintype ι] (F : Family ι (Grid.Op β κ))
    {S U : Finset (Occ β κ)} {v : Poly β κ} (P : δ → Block ι) (d : δ → ℕ)

/-- Products act from the right. Every suffix stays in the occupations
reachable with the sum of its own degree bounds. -/
theorem product_support (hv : v.support ⊆ S) (es : List δ)
    (hd : ∀ e ∈ es, (P e).Degree (d e)) :
    ((es.map (fun e => (P e).wick F)).prod v).support ⊆ reach F S (es.map d).sum := by
  induction es with
  | nil => simpa only [List.map_nil,List.prod_nil,Module.End.one_apply,List.sum_nil,reach]
  | cons e es ih =>
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply,List.map_cons,List.sum_cons,Nat.add_comm]
    exact block_support F (ih fun a ha => hd a (List.mem_cons_of_mem _ ha))
      _ (hd e List.mem_cons_self)

/-- The cutoff may be any larger finite occupation set. Coefficients and
the number of degree-zero factors never enter the support bound. -/
theorem compress_product (hv : v.support ⊆ S) (es : List δ)
    (hd : ∀ e ∈ es, (P e).Degree (d e)) (hU : reach F S (es.map d).sum ⊆ U) :
    (es.map (fun e => compress U ((P e).wick F))).prod v =
      (es.map (fun e => (P e).wick F)).prod v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have htail : ∀ a ∈ es, (P a).Degree (d a) :=
      fun a ha => hd a (List.mem_cons_of_mem _ ha)
    have hsub : reach F S (es.map d).sum ⊆ U := by
      rw [List.map_cons,List.sum_cons] at hU
      exact (reach_mono F S (Nat.le_add_left _ _)).trans hU
    have ht := (product_support F P d hv es htail).trans hsub
    have ha := (product_support F P d hv (e::es) hd).trans hU
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply,ih htail hsub,
      List.map_cons,List.prod_cons,Module.End.mul_apply]
    exact compress_on ht ha

#print axioms product_support
#print axioms compress_product
end ADM.SplitWick.FiniteCut
