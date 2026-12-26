import Formal.RingBundle

/-!
Transfer the strict score gap to the original ungrouped trial. No
assumption on internal laboratory operations or terminal calibration is
needed. In particular the root factor counts each original site once.
-/
noncomputable section
namespace RingBundle
open RingProduct RingObservation RingAffine RingGap RingSignal RingLocal RingLabs
open RingRows RingTensor RingCode RingPure RingBell RingGram RingCrossing
open Matrix
open scoped ComplexOrder MatrixOrder

universe u

variable {E J K : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype K] [DecidableEq K] [Nonempty K]
    {e : Basis E J K} {S : Layout} {m : Mode} (G : Grouping e m S)

theorem scaled_flat (m : Mode) (f : Site → ℝ) (H : Labs S)
    (h : ∀ p ∈ used m, H p = f p • 1) (z w : Cell) :
    born m (read H) z w = ∏ p ∈ used m, f p := by
  have a := h .endA (by cases m <;> decide)
  have c := h .endC (by cases m <;> decide)
  have u := h .satP (by cases m <;> decide)
  have v := h .satQ (by cases m <;> decide)
  unfold born tests
  cases m
  · simp [hub,A,C,P,Q,RingLabs.read,a,c,u,v,identity_block,bell_one,used]
    ring
  · have b := h .hubB (by decide)
    simp [hub,A,C,B,P,Q,RingLabs.read,a,c,b,u,v,identity_block,tensor_smul_left,tensor_smul_right,
      tensor_one,smul_smul,bell_one,used]
    ring

namespace Grouping

omit [DecidableEq E] [Nonempty E] [Fintype J] [DecidableEq J] [Nonempty J] [Nonempty K] in
theorem flat (z w : Cell) : G.testsAt (reference E K) z w = base E K := by
  let t : ℝ := 1 / (Fintype.card K : ℝ)
  let f : Site → ℝ := fun p =>
    if h : p ∈ used m then t ^ Fintype.card (Team G.group ⟨p,h⟩) else 0
  have h : ∀ p ∈ used m, G.restricted (reference E K) p = f p • 1 := by
    intro p hp
    simp only [restricted,reference,f,dif_pos hp]
    exact reduce_mixed _ t
  rw [testsAt,scaled_flat m f _ h,← Finset.prod_coe_sort]
  calc
    _ = ∏ p : Active m, ∏ _i : Team G.group p, t := by
      apply Finset.prod_congr rfl
      intro p _
      simp only [f,dif_pos p.property,Finset.prod_const,Finset.card_univ]
    _ = ∏ _i : E, t := Fintype.prod_fiberwise G.group (fun _ => t)
    _ = base E K := by rw [Finset.prod_const,Finset.card_univ]; rfl

omit [DecidableEq J] [Nonempty J] in
theorem model {V : Type u} {R : RingHaar.Ring E} {T : History V} {H : V → States E K}
    {s : V → ℝ} {o : V} (h : Trial e R T H s o) :
    Model T m (fun i => G.testsAt (H i)) (fun i => RingGrid.cost E * loss e H s i) := by
  refine ⟨fun z w => h.process.fair _ (G.tests_separate z w),
    T.mul _ h.fair_loss,?_,?_⟩
  · intro i j next
    obtain ⟨_,site⟩ := h.process.step i
    exact local_step (G.valid_data (h.process.ok i)) (G.valid_data (h.process.ok j))
      ⟨_,read_changes (G.locality (site j next))⟩ m
  · intro i term
    obtain ⟨v,U,hv,d⟩ := h.loss_last i term
    let k := Classical.arbitrary E
    have b := RingGrid.defect_bound (G.amplitude v) G.onto U k
    have ok := G.valid_data (h.process.ok i)
    rw [hv,G.row,read_rank] at ok
    rw [testsAt,hv,G.row,read_rank,d]
    exact ⟨_,allowed_pure m _ ok,born_pure m _ _,b⟩

include G in
theorem transfer (many : 2 ≤ Fintype.card E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type u} {R : RingHaar.Ring E} {T : History V}
      {H : V → States E K} {s : V → ℝ} {o : V}, Trial e R T H s o →
      s o ≤ RingScore.optimum (Fintype.card E) - δ := by
  obtain ⟨p,q⟩ := base_ok E K
  obtain ⟨a,ha,lower⟩ := uniform_gap.{u} m _ p q
  have hm := Finset.card_pos.mpr (show middle.Nonempty from ⟨_,ref_middle m⟩)
  have hc : 0 < RingGrid.cost E := by unfold RingGrid.cost; positivity
  have hs : 0 < coeffScore E K := mul_pos (by norm_num)
    (RingScore.scale_pos (Fintype.card_pos (α := E)) p)
  refine ⟨a / (RingGrid.cost E * coeffScore E K), by positivity, ?_⟩
  intro V R T H s o h
  have b := lower (G.model h) o (by rw [h.initial]; exact G.flat)
  rw [h.loss_root many,← mul_assoc,mul_comm] at b
  exact le_sub_comm.mp ((div_le_iff₀ (mul_pos hc hs)).mpr b)

end Grouping
end RingBundle
