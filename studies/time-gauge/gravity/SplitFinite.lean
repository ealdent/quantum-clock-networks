import SplitFiniteCutoff

/-! # One increasing family of exact finite compressions for all ADM products -/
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

open SplitADM (Slot E)

theorem product_at {j : ℕ} {v : Poly Frequency Slot} (hv : threshold v ≤ j)
    (es : List E) (hj : (es.map ADM.Split.degree).sum ≤ j) :
    (es.map (fun e => compress (cutoff j) (W.action e j))).prod v =
      (es.map (fun e => W.action e j)).prod v :=
  chart_product_at hv (grid (W.index j)) ADM.Split.degree es
    (fun e _ => degree_grid _ e) hj

theorem support_product_at {j : ℕ} {v : Poly Frequency Slot} (hv : threshold v ≤ j)
    (es : List E) (hj : (es.map ADM.Split.degree).sum ≤ j) :
    ((es.map (fun e => W.action e j)).prod v).support ⊆ cutoff j :=
  (product_support (W.system (W.index j) Slot) (grid (W.index j)) ADM.Split.degree
    (seed_support hv) es (fun e _ => degree_grid _ e)).trans (reach_cutoff hj)

/-- The starting index depends only on the input support. Even the list and
the coefficients may vary with the grid within this total degree budget. -/
theorem uniform_product (v : Poly Frequency Slot) :
    ∀ᶠ j in atTop, ∀ es : List E, (es.map ADM.Split.degree).sum ≤ j →
      (es.map (fun e => compress (cutoff j) (W.action e j))).prod v =
        (es.map (fun e => W.action e j)).prod v :=
  (eventually_ge_atTop (threshold v)).mono fun _ h => product_at h

theorem eventually_product (es : List E) (v : Poly Frequency Slot) :
    ∀ᶠ j in atTop, (es.map (fun e => compress (cutoff j) (W.action e j))).prod v =
      (es.map (fun e => W.action e j)).prod v := by
  filter_upwards [uniform_product v,eventually_ge_atTop (es.map ADM.Split.degree).sum]
    with j h hj
  exact h es hj

theorem eventually_action (e : E) (v : Poly Frequency Slot) :
    ∀ᶠ j in atTop, compress (cutoff j) (W.action e j) v = W.action e j v := by
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
    eventually_product [e] v

theorem eventually_power (e : E) (k : ℕ) (v : Poly Frequency Slot) :
    ∀ᶠ j in atTop, (compress (cutoff j) (W.action e j) ^ k) v = (W.action e j ^ k) v := by
  simpa only [List.map_replicate,List.prod_replicate] using
    eventually_product (List.replicate k e) v

#print axioms product_at
#print axioms support_product_at
#print axioms uniform_product
#print axioms eventually_product
#print axioms eventually_action
#print axioms eventually_power
end ADM.SplitWick.FiniteCut
