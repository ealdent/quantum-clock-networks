import SplitFiniteProduct
import SplitADMBase

/-! # A common increasing exhaustion of Fourier occupations -/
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

/-- A finite graph records the complete occupation, including all
multiplicities. Encoding the graph gives an injective natural index. -/
def code (m : Occ Frequency Slot) : ℕ := Encodable.encode m.graph

theorem code_injective : Function.Injective code :=
  Encodable.encode_injective.comp (Finsupp.graph_injective _ _)

/-- The vacuum is included even before its index is reached. -/
def seed (j : ℕ) : Finset (Occ Frequency Slot) :=
  insert 0 ((range (j+1)).preimage code code_injective.injOn)

def threshold (v : Poly Frequency Slot) : ℕ := v.support.sup code

theorem seed_support {v : Poly Frequency Slot} {j : ℕ} (h : threshold v ≤ j) :
    v.support ⊆ seed j := by
  intro m hm
  exact mem_insert_of_mem (mem_preimage.mpr (mem_range_succ_iff.mpr
    ((Finset.le_sup (f := code) hm).trans h)))

/-- For each grid up through j include every occupation reachable from
its own seed in at most its own index many field applications. -/
def cutoff (j : ℕ) : Finset (Occ Frequency Slot) :=
  (range (j+1)).biUnion fun i => reach (W.system (W.index i) Slot) (seed i) i

theorem cutoff_mono : Monotone cutoff := by
  intro i j hij
  exact biUnion_subset_biUnion_of_subset_left _ (range_mono (Nat.succ_le_succ hij))

theorem reach_cutoff {r j : ℕ} (hr : r ≤ j) :
    reach (W.system (W.index j) Slot) (seed j) r ⊆ cutoff j := by
  intro m hm
  exact mem_biUnion.mpr ⟨j,mem_range_succ_iff.mpr le_rfl,reach_mono _ _ hr hm⟩

theorem seed_cutoff (j : ℕ) : seed j ⊆ cutoff j := by
  simpa only [reach] using reach_cutoff (Nat.zero_le j)

theorem vacuum_mem (j : ℕ) : (0 : Occ Frequency Slot) ∈ cutoff j :=
  seed_cutoff j (mem_insert_self _ _)

theorem eventually_support (v : Poly Frequency Slot) :
    ∀ᶠ j in atTop, v.support ⊆ cutoff j :=
  (eventually_ge_atTop (threshold v)).mono fun j h => (seed_support h).trans (seed_cutoff j)

theorem eventually_proj (v : Poly Frequency Slot) :
    ∀ᶠ j in atTop, proj (cutoff j) v = v :=
  (eventually_support v).mono fun _ h => proj_on h

/-- This includes chart families chosen after the grid index and after
the threshold. Only the total of the word length bounds is constrained. -/
theorem chart_product_at {j : ℕ} {v : Poly Frequency Slot} (hv : threshold v ≤ j)
    {δ : Type} (P : δ → ADM.Split.Chart (W.index j) Slot) (d : δ → ℕ) (es : List δ)
    (hd : ∀ e ∈ es, (P e).Degree (d e)) (hj : (es.map d).sum ≤ j) :
    (es.map (fun e => compress (cutoff j) ((P e).wick (W.system (W.index j) Slot)))).prod v =
      (es.map (fun e => (P e).wick (W.system (W.index j) Slot))).prod v :=
  compress_product (W.system (W.index j) Slot) P d (seed_support hv) es hd (reach_cutoff hj)

#print axioms code_injective
#print axioms seed_support
#print axioms cutoff_mono
#print axioms reach_cutoff
#print axioms seed_cutoff
#print axioms vacuum_mem
#print axioms eventually_support
#print axioms eventually_proj
#print axioms chart_product_at
end ADM.SplitWick.FiniteCut
