import SliceLinearRecord
import SliceConeClassification

/-! # A vanishing return test forces equal speeds and oriented normals -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}
variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}
variable {B : Submodule ℝ (Row ι)}

theorem FlatAt.top (h : FlatAt B i S) (hi : i ∈ S) (hj : j ∈ S)
    (hr : ∀ i, r i ≠ 0) (hb : ∀ i, b i < a i)
    (hl : LocalControl B Finset.univ r a b) :
    a i = a j ∧ (b i = b j → r i = r j) := by
  obtain ⟨d,hd,hm⟩ := Finset.exists_max_image S a ⟨i,hi⟩
  have hv := (hl.record i S hi).spread hr hm (fun k _ => hb k)
  have he := (h.spread hi hd hv).symm
  have ha := (reading_max rfl (hb i) (hr d) he (hb d)).1
  exact reading_max ha.symm (hb j) (hr i) (h.spread hi hj hv) (hb i)

theorem FlatAt.triple (h : FlatAt B i S) (hi : i ∈ S) (hj : j ∈ S)
    (hr : ∀ i, r i ≠ 0) (hb : ∀ i, b i < a i)
    (hl : LocalControl B Finset.univ r a b) :
    r i = r j ∧ a i = a j ∧ b i = b j := by
  have hf := h.top hi hj hr hb hl
  have hg := h.top hi hj hr (fun k => neg_lt_neg (hb k)) hl.reflect
  have he : b i = b j := neg_injective hg.1
  exact ⟨hf.2 he,hf.1,he⟩

theorem FlatAt.force (h : FlatAt B i S) (hi : i ∈ S) (hj : j ∈ S) (hz : z ∈ Multi.common F)
    (ht : ∀ T : Test F, T.z.1 = z.1 → raw T ∈ B) :
    (F i).n z = (F j).n z ∧ (F i).g z.1 = (F j).g z.1 := by
  let r k := timeForm (F i) z ((F k).n z)
  let q k := pull (F i) z ((F k).n z)
  have hr (k : ι) : r k ≠ 0 := timeForm_ne (hz i) (hz k)
  have hd (l : Cov) (hl : l ≠ 0) : r i = r j ∧ l (q i) = l (q j) ∧
      l ((F i).up z l) = l ((F j).up z l) := by
    have hm (k : ι) := mass_pos (hz k) hl
    obtain ⟨h₀,h₁,h₂⟩ := h.triple hi hj hr (fun k => speeds (hr k) (hm k))
      (propagate hz ht i hl)
    rw [← h₀] at h₁ h₂
    exact ⟨h₀,recover_speeds (hr i) (hm i) (hm j) h₁ h₂⟩
  have he := (hd _ (ray_ne 0 0)).1
  have hq : q i = q j := by
    funext k
    have e := (hd _ (ray_ne k k)).2.1
    simp only [ray,axisCov,ContinuousLinearMap.add_apply,ContinuousLinearMap.proj_apply] at e
    linarith
  have hn' : (F i).n z = (F j).n z := by
    calc
      _ = r i • (F i).n z + z.2 (q i) := (split (hz i) _).symm
      _ = _ := by rw [he,hq]; exact split (hz i) _
  exact ⟨hn',recover_normal (hz i) (hz j) hn' (fun l hl => (hd l hl).2.2)⟩

#print axioms FlatAt.top
#print axioms FlatAt.triple
#print axioms FlatAt.force

end Accuracy

end ADM.Slice
