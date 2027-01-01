import SliceSampleRegime
import SliceSampleLimit

/-! # The positive sector recovers generators, their ordered products and the geometric inverse term -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Sample
open Pair Shift Hardy
variable {b : Direct.Bundle} {S : Finset X} {T : ℝ → Surface → ℂ}
  {N M : X → ℝ} {B C : X → X}
  (ht : Direct.Symbolic b S T) (ψ : Shift.H)
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, MeasurableSpace (ι n)]
  [∀ n, MeasurableSingletonClass (ι n)] (tag : ∀ n, ℝ → ι n) (hm : ∀ n, Measurable (tag n))
  (r : ∀ n, ι n → ℝ)
  (hc : ∀ η, Tendsto (fun n => b.p (r n (tag n η))) atTop (𝓝 (b.p η)))
  (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
  (hn' : Regular S ℝ M) (hb' : Regular S X C) (A : Surface)

def packets (n m : ℕ) := promote b.patch S m (atom ht ψ (tag n) (hm n) (r n))

include hc

theorem recover_gen :
    Recovers (fun n m => gen b (unsharp (tag n) (hm n)) (r n) h hn hb
      (packets ht ψ tag hm r n m)) (atSurface b.patch S A)
      ((Direct.gen b h hn hb ((Direct.bundleCore b S).rep ⟨ht.tensor ψ,ht.in_core ψ⟩)).val A) := by
  refine recovers (Φ := fun n => gen b (Cell.proj (tag n) (hm n)) (r n) h hn hb
    (atom ht ψ (tag n) (hm n) (r n))) ?_ ?_
  · intro n
    exact (promoted _).apply_gen (r n) h hn hb (near (tag n) (hm n))
  · exact gen_limit ht ψ tag hm r hc h hn hb A

theorem recover_gen_mul :
    Recovers (fun n m => (gen b (unsharp (tag n) (hm n)) (r n) h hn hb *
      gen b (unsharp (tag n) (hm n)) (r n) h hn' hb')
      (packets ht ψ tag hm r n m)) (atSurface b.patch S A)
      (((Direct.gen b h hn hb * Direct.gen b h hn' hb') ((Direct.bundleCore b S).rep ⟨ht.tensor ψ,ht.in_core ψ⟩)).val A) := by
  refine recovers (Φ := fun n => (gen b (Cell.proj (tag n) (hm n)) (r n) h hn hb *
      gen b (Cell.proj (tag n) (hm n)) (r n) h hn' hb')
    (atom ht ψ (tag n) (hm n) (r n))) ?_ ?_
  · intro n
    exact (promoted _).apply_pair (r n) h hn hb hn' hb' (near (tag n) (hm n))
  · exact gen_mul_limit ht ψ tag hm r hc h hn hb hn' hb' A

theorem recover_raised :
    Recovers (fun n m => raised b (unsharp (tag n) (hm n)) (r n) h hn hb hn' hb'
      (packets ht ψ tag hm r n m)) (atSurface b.patch S A)
      ((Direct.raised b h hn hb hn' hb' ((Direct.bundleCore b S).rep ⟨ht.tensor ψ,ht.in_core ψ⟩)).val A) := by
  refine recovers (Φ := fun n => raised b (Cell.proj (tag n) (hm n)) (r n) h hn hb hn' hb'
    (atom ht ψ (tag n) (hm n) (r n))) ?_ ?_
  · intro n
    exact (promoted _).apply_raised (r n) h hn hb hn' hb' (near (tag n) (hm n))
  · exact raised_limit ht ψ tag hm r hc h hn hb hn' hb' A

#print axioms recover_gen
#print axioms recover_gen_mul
#print axioms recover_raised

end Sample

end ADM.Slice
