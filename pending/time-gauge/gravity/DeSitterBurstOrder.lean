import DeSitterBurstNorm

/-! # Changing the enumeration only changes the order of the first pair -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Burst


def swap (g : Triad) : Triad :=
  ⟨g.b,g.a,g.d,g.ab.symm,g.bd,g.ad,by rw [add_comm,g.sum]⟩

theorem twice (g : Triad) : swap (swap g) = g := rfl

def orient (e : Catalog) (g : Triad) : Ordered e :=
  if h : e.symm g.a < e.symm g.b then ⟨g,h⟩ else
    ⟨swap g,lt_of_le_of_ne (le_of_not_gt h) (g.ij e).symm⟩

theorem orient_of (e : Catalog) (g : Ordered e) : orient e g.val = g := by
  rw [orient,dif_pos g.property]

theorem orient_swap (e : Catalog) (g : Triad) : orient e (swap g) = orient e g := by
  apply Subtype.ext
  by_cases h : e.symm g.a < e.symm g.b
  · rw [orient,dif_neg (show ¬e.symm (swap g).a < e.symm (swap g).b from not_lt_of_ge h.le),
      orient,dif_pos h]
    rfl
  · have h' : e.symm (swap g).a < e.symm (swap g).b :=
      lt_of_le_of_ne (le_of_not_gt h) (g.ij e).symm
    rw [orient,dif_pos h',orient,dif_neg h]

theorem orient_orient (e f : Catalog) (g : Triad) :
    orient e (orient f g).val = orient e g := by
  by_cases h : f.symm g.a < f.symm g.b
  · have he : (orient f g).val = g := by rw [orient,dif_pos h]
    rw [he]
  · have he : (orient f g).val = swap g := by rw [orient,dif_neg h]
    rw [he,orient_swap]

def reorder (e f : Catalog) : Ordered e ≃ Ordered f where
  toFun g := orient f g.val
  invFun h := orient e h.val
  left_inv g := (orient_orient _ _ _).trans (orient_of e g)
  right_inv h := (orient_orient _ _ _).trans (orient_of f h)

theorem reorder_support (e f : Catalog) (g : Ordered e) :
    ((reorder e f g).val).support = g.val.support := by
  change (orient f g.val).val.support = _
  rw [orient]
  split
  · rfl
  · exact Finset.insert_comm _ _ _

theorem reorder_sumK (e f : Catalog) (g : Ordered e) :
    sumK (reorder e f g).val = sumK g.val := by
  change sumK (orient f g.val).val = _
  rw [orient]
  split
  · rfl
  · simp only [sumK,swap,add_comm (siteK g.val.b) (siteK g.val.a)]

theorem reordered_pair (e f : Catalog) (c t : ℝ) (A B : Ordered f → ℂ)
    (ha : Summable (fun g => ‖A g‖^2)) (hb : Summable (fun g => ‖B g‖^2)) :
    ⟪synth e c t (A ∘ reorder e f),synth e c t (B ∘ reorder e f)⟫_ℂ =
      ⟪synth f c t A,synth f c t B⟫_ℂ := by
  have h₁ := pair_sum e c t (B ∘ reorder e f) (A ∘ reorder e f)
    ((reorder e f).summable_iff.mpr hb) ((reorder e f).summable_iff.mpr ha)
  have h₂ := pair_sum f c t B A hb ha
  rw [← h₁.tsum_eq,← h₂.tsum_eq]
  exact (reorder e f).tsum_eq (fun g => 2 * ((starRingEnd ℂ) (A g) * B g))

#print axioms reorder
#print axioms reorder_support
#print axioms reorder_sumK
#print axioms reordered_pair

end Burst

end ADM.Quantum.HJ.Flow.DeSitter.Torus
