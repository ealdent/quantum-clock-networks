import Shift
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral

/- Overlaps are smooth functions of the amount by which one state is moved, in all directions of the half-plane. -/
namespace Halfplane
open Swaps Mirror Weave Entries Relations Shift

/-- The amounts that go to the right. -/
def right : Set ℂ := {k | 0 < k.re}

theorem right_open : IsOpen right := isOpen_lt continuous_const Complex.continuous_re

/-- States whose points and coefficients depend smoothly on a number in the half-plane. -/
inductive Fine : (ℂ → Acts) → Prop
  | bare : Fine fun _ => bare
  | put {z : ℂ → Right} (hz : DifferentiableOn ℂ (fun k => (z k).1) right) (c d : Bool) {s : ℂ → Acts} : Fine s → Fine fun k => put ((z k, c), d) (s k)
  | zero : Fine fun _ => 0
  | add {r s : ℂ → Acts} : Fine r → Fine s → Fine fun k => r k + s k
  | smul {m : ℂ → ℂ} (hm : DifferentiableOn ℂ m right) {s : ℂ → Acts} : Fine s → Fine fun k => m k • s k

theorem Fine.wipe {s : ℂ → Acts} (h : Fine s) : ∀ (a b : Bool) (y : Right), Fine fun k => Entries.wipe a b y.1 (s k) := by
  induction h with
  | bare =>
    intro a b y
    simp only [wipe_bare]
    split_ifs
    · exact Fine.bare
    · exact Fine.zero
  | @put z hz c d s _ ih =>
    intro a b y
    have cs : DifferentiableOn ℂ (fun k => y.1 + (z k).1) right := hz.const_add y.1
    have ne : ∀ k ∈ right, (y.1 + (z k).1) ^ 2 - 1 ≠ 0 := fun k _ => Relations.square_ne _ _
    simp only [wipe_put]
    refine Fine.smul (((cs.pow 2).sub_const 1).inv ne) (((Fine.smul (cs.mul (cs.sub_const 1)) ((ih a b y).put hz c d)).add (Fine.smul cs ((ih c b y).put hz a d))).add ?_)
    split_ifs
    · simp only [Fintype.sum_bool]
      have two : ∀ m : Bool, Fine fun k => (y.1 + (z k).1 - 1) • Swaps.put ((z k, c), m) (Entries.wipe a m y.1 (s k)) + Swaps.put ((z k, a), m) (Entries.wipe c m y.1 (s k)) := fun m =>
        (Fine.smul (cs.sub_const 1) ((ih a m y).put hz c m)).add ((ih c m y).put hz a m)
      exact (two true).add (two false)
    · exact Fine.zero
  | zero => intro a b y; simp only [map_zero]; exact Fine.zero
  | add _ _ h h' => intro a b y; simp only [map_add]; exact (h a b y).add (h' a b y)
  | smul hm _ h => intro a b y; simp only [map_smul]; exact (h a b y).smul hm

theorem Fine.close {s : ℂ → Acts} (h : Fine s) : DifferentiableOn ℂ (fun k => Entries.close (s k)) right := by
  induction h with
  | bare => exact differentiableOn_const _
  | put _ c d _ ih =>
    simp only [close_put]
    split_ifs
    · exact ih
    · exact differentiableOn_const _
  | zero => simp only [map_zero]; exact differentiableOn_const _
  | add _ _ h h' => simp only [map_add]; exact h.add h'
  | smul hm _ h => simp only [map_smul, smul_eq_mul]; exact hm.mul h

theorem Fine.meet (u : Word Place) : ∀ {s : ℂ → Acts}, Fine s → DifferentiableOn ℂ (fun k => Entries.meet (word u) (s k)) right := by
  induction u with
  | nil =>
    intro s h
    have : ∀ k, Entries.meet (word []) (s k) = Entries.close (s k) := fun k => meet_bare _
    simp only [this]
    exact h.close
  | cons p u ih =>
    obtain ⟨⟨y, a⟩, b⟩ := p
    intro s h
    simp only [← put_word, meet_put]
    exact ih (h.wipe a b y)

/-- A state moved by any amount that does not go to the left. For the other amounts the value plays no role. -/
noncomputable def go (k : ℂ) : State →ₗ[ℂ] State := if h : 0 ≤ k.re then move ⟨k, h⟩ else 0

theorem go_eq {k : ℂ} (h : 0 ≤ k.re) : go k = move ⟨k, h⟩ := dif_pos h

/-- A point moved in the same way. -/
noncomputable def point (z : Right) (k : ℂ) : Right := if h : 0 ≤ k.re then shifted ⟨k, h⟩ z else z

theorem point_eq (z : Right) {k : ℂ} (h : 0 ≤ k.re) : point z k = shifted ⟨k, h⟩ z := dif_pos h

theorem point_smooth (z : Right) : DifferentiableOn ℂ (fun k => (point z k).1) right := by
  refine DifferentiableOn.congr (f := fun k => z.1 + k) (differentiableOn_id.const_add z.1) fun k hk => ?_
  rw [point_eq z (le_of_lt hk)]
  rfl

theorem word_fine (w : Word Place) : Fine fun k => word (w.map fun l => ((point l.1.1 k, l.1.2), l.2)) := by
  induction w with
  | nil => exact Fine.bare
  | cons p r ih =>
    obtain ⟨⟨z, a⟩, b⟩ := p
    simp only [List.map_cons, ← put_word]
    exact ih.put (point_smooth z) a b

/-- **Overlaps are smooth in the amount by which a state is moved.** -/
theorem product_smooth (q r : State) : DifferentiableOn ℂ (fun k => product q (go k r)) right := by
  obtain ⟨s, rfl⟩ := state_surjective q
  obtain ⟨t, rfl⟩ := state_surjective r
  have e : ∀ k ∈ right, product (state s) (go k (state t)) = meet s (spread (fun w => word (w.map fun l => ((point l.1.1 k, l.1.2), l.2))) t) := fun k hk => by
    rw [go_eq (le_of_lt hk), move_state, product_state, shift]
    congr 3
    funext w
    refine congrArg word (List.map_congr_left fun l _ => ?_)
    rw [point_eq _ (le_of_lt hk)]
  refine DifferentiableOn.congr ?_ e
  induction s using every with
  | zero => simp only [map_zero, LinearMap.zero_apply]; exact differentiableOn_const _
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply]
    exact (hx fun k hk => by rw [go_eq (le_of_lt hk), move_state, product_state, shift]; congr 3; funext w; refine congrArg word (List.map_congr_left fun l _ => ?_); rw [point_eq _ (le_of_lt hk)]).add
      (hy fun k hk => by rw [go_eq (le_of_lt hk), move_state, product_state, shift]; congr 3; funext w; refine congrArg word (List.map_congr_left fun l _ => ?_); rw [point_eq _ (le_of_lt hk)])
  | mul a x hx =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact (hx fun k hk => by rw [go_eq (le_of_lt hk), move_state, product_state, shift]; congr 3; funext w; refine congrArg word (List.map_congr_left fun l _ => ?_); rw [point_eq _ (le_of_lt hk)]).const_mul a
  | one u =>
    clear e
    refine Fine.meet u ?_
    induction t using every with
    | zero => simp only [map_zero]; exact Fine.zero
    | add x y hx hy => simp only [map_add]; exact hx.add hy
    | mul a x hx => simp only [map_smul]; exact Fine.smul (differentiableOn_const _) hx
    | one w => simp only [spread_word]; exact word_fine w

#print axioms right_open
#print axioms Fine.wipe
#print axioms Fine.close
#print axioms Fine.meet
#print axioms go_eq
#print axioms point_eq
#print axioms point_smooth
#print axioms word_fine
#print axioms product_smooth
end Halfplane
