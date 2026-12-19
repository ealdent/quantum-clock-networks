import Formal.RingForest

/-!
Embed the sixteen test words into any number of sensing bits. Each edge
copies one of the four displayed bits. Surjectivity keeps both constants
and guarantees that all other displayed words really are nonconstant.
-/
noncomputable section
namespace RingGrid
open RingTensor RingRows RingPure RingLimit RingForest

variable {E : Type*} [Fintype E] [DecidableEq E]

def digit (x y : Four) : Four → Bit := ![hi x,lo x,hi y,lo y]
def word (g : E → Four) (x y : Four) : Finset E :=
  Finset.univ.filter (fun i => digit x y (g i) = 1)

omit [DecidableEq E] in
theorem mem_word (g : E → Four) (x y : Four) (i : E) :
    i ∈ word g x y ↔ digit x y (g i) = 1 := by simp [word]

omit [DecidableEq E] in
theorem word_zero (g : E → Four) : word g 0 0 = ∅ := by
  ext i
  rw [mem_word]
  have h : ∀ j, digit 0 0 j ≠ 1 := by decide
  simp [h]

omit [DecidableEq E] in
theorem word_one (g : E → Four) : word g 3 3 = Finset.univ := by
  ext i
  rw [mem_word]
  have h : ∀ j, digit 3 3 j = 1 := by decide
  simp [h]

omit [DecidableEq E] in
theorem word_injective {g : E → Four} (onto : Function.Surjective g)
    {x y a b : Four} (same : word g x y = word g a b) : x = a ∧ y = b := by
  have d (j) : digit x y j = digit a b j := by
    obtain ⟨i,rfl⟩ := onto j
    have eq : digit x y (g i) = 1 ↔ digit a b (g i) = 1 := by
      rw [← mem_word,← mem_word,same]
    exact (by decide : ∀ u v : Bit, (u = 1 ↔ v = 1) → u = v) _ _ eq
  have a₀ : hi x = hi a := d 0
  have a₁ : lo x = lo a := d 1
  have b₀ : hi y = hi b := d 2
  have b₁ : lo y = lo b := d 3
  exact ⟨by rw [← pair_bits x,a₀,a₁,pair_bits], by rw [← pair_bits y,b₀,b₁,pair_bits]⟩

theorem ordinary_response {g : E → Four} (onto : Function.Surjective g)
    (b : Finset E → ℂ) {x y : Four} (o : ordinary x y) :
    response b (word g x y) = b (word g x y) := by
  apply if_neg
  rintro (h|h)
  · exact o.1 (word_injective onto (h.trans (word_zero g).symm))
  · exact o.2 (word_injective onto (h.trans (word_one g).symm))

def group (g : E → Four) (U : Report E) (d : E) (k : Four) (x : Bit) :=
  ∏ i, if g i = k ∧ x = 1 then correction U d i else 1

theorem unit (g : E → Four) (U : Report E) (d : E) (k : Four) (x : Bit) :
    ‖group g U d k x‖ = 1 := by
  rw [group,norm_prod]
  apply Finset.prod_eq_one
  intro i _
  split
  · exact correction_norm _ _ _
  · exact norm_one

theorem by_group (g : E → Four) (U : Report E) (d : E) (x y : Four) :
    gauge U d (word g x y) =
      group g U d 0 (hi x) * group g U d 1 (lo x) *
      group g U d 2 (hi y) * group g U d 3 (lo y) := by
  simp only [RingForest.gauge,word,Finset.prod_filter,group,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  generalize g i = k
  fin_cases k <;> simp [digit]

/-- Assign t only once in the two-link case, to the first endpoint. -/
def rotation (m : Mode) (g : E → Four) (U : Report E) (d : E) : Rotation :=
  let f := group g U d
  match m with
  | .single =>
    ⟨fun x => f 0 (hi x) * f 1 (lo x),fun y => f 2 (hi y) * f 3 (lo y),fun _ => 1,
      fun _ => by simp [f,unit],fun _ => by simp [f,unit],fun _ => norm_one⟩
  | .double =>
    ⟨fun x => f 2 (hi x) * f 0 (lo x),fun x => f 1 (lo x),fun y => f 3 y,
      fun _ => by simp [f,unit],fun _ => unit _ _ _ _ _,fun _ => unit _ _ _ _ _⟩

theorem split_phase (m : Mode) (g : E → Four) (U : Report E) (d : E) (x y : Four) :
    phase m (rotation m g U d) x y = gauge U d (word g x y) := by
  rw [by_group]
  cases m <;> simp only [phase,rotation,hi_pair,lo_pair] <;> ring

def Realizes (m : Mode) (g : E → Four) (v : Row) (b : Finset E → ℂ) :=
  ∀ x y, b (word g x y) = amp m v x y * weight m

variable {m : Mode} {g : E → Four} {v : Row} {b : Finset E → ℂ}

theorem entry (h : Realizes m g v b) (U : Report E) (d : E) (x y : Four) :
    amp m (rotate m (rotation m g U d) v) x y = gauge U d (word g x y) * b (word g x y) := by
  rw [rotate_amp,split_phase,h]

theorem central_entry (h : Realizes m g v b) (U : Report E) (d : E) :
    center (amp m (rotate m (rotation m g U d) v)) = central b := by
  rw [center,entry h,entry h,word_zero,word_one,gauge_full,RingForest.gauge,Finset.prod_empty,one_mul,one_mul]
  rfl

def cost (E : Type*) [Fintype E] := (middle.card : ℝ) * (Fintype.card E : ℝ)^2

theorem defect_bound (h : Realizes m g v b) (onto : Function.Surjective g)
    (U : Report E) (d : E) :
    defect m (rotate m (rotation m g U d) v) ≤ cost E * energy b U := by
  calc
    _ ≤ ∑ _z ∈ middle, (Fintype.card E : ℝ)^2 * energy b U := by
      apply Finset.sum_le_sum
      intro z hz
      rw [central_entry h,entry h,← ordinary_response onto b (mem_middle.mp hz)]
      exact calibrated_distance _ _ _ _
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,cost,mul_assoc]

end RingGrid
