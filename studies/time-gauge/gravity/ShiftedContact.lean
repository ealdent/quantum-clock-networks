import SplitTranslation
import SplitContact

/-! # Local differential operators and their translated graphs

At fixed separation e, a contact operator is a finite sum of maps
along x ↦ x, x ↦ x+e and x ↦ x−e. Each summand has finite commutator
order against input multiplication by s and output multiplication by
the corresponding translate of s. The definitions use periodic fields
on the cover, so the graph condition is modulo the torus periods.
-/
noncomputable section
namespace Wheeler
open TorusSpace Contact
variable {J : Type} {e : Point}
set_option synthInstance.maxHeartbeats 135000
set_option maxHeartbeats 650000

def Offset (e t : Point) := t = 0 ∨ t = e ∨ t = -e

def AlongGraph (t : Point) (T : Module.End ℝ (Fields J)) :=
  ∀ s, Local (fieldMult J s) (fieldMult J (translate t s)) T

inductive GraphContact (e : Point) : Module.End ℝ (Fields J) → Prop
  | one {t T} (ht : Offset e t) (h : AlongGraph t T) : GraphContact e T
  | add {S T} (a : GraphContact e S) (b : GraphContact e T) : GraphContact e (S + T)
  | smul {S} (a : GraphContact e S) (c : ℝ) : GraphContact e (c • S)

def GraphSeparated (e : Point) (v w : Fields J) :=
  ∀ t, Offset e t → ∀ i j, translate t (v i) * w j = 0

namespace GraphContact
variable {T S : Module.End ℝ (Fields J)}

theorem diagonal (h : ∀ s, Local (fieldMult J s) (fieldMult J s) T) : GraphContact e T :=
  .one (t := 0) (.inl rfl) (fun s => by rw [translate_zero]; exact h s)

theorem zero : GraphContact e (0 : Module.End ℝ (Fields J)) :=
  diagonal (fun _ => Local.zero _ _)

theorem sub (a : GraphContact e S) (b : GraphContact e T) : GraphContact e (S - T) := by
  have e' : S - T = S + (-1:ℝ) • T := by
    apply LinearMap.ext
    intro v
    funext i
    apply eval_ext
    intro x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, map_add, map_neg, map_smul,
      smul_eq_mul, neg_one_mul, sub_eq_add_neg]
  rw [e']
  exact a.add (b.smul _)

theorem sum {ι : Type} (s : Finset ι) (F : ι → Module.End ℝ (Fields J))
    (h : ∀ i, GraphContact e (F i)) : GraphContact e (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h _).add ih

theorem precomp (a : GraphContact e T) (h : ∀ s, Local (fieldMult J s) (fieldMult J s) S) :
    GraphContact e (T.comp S) := by
  induction a with
  | one ht a => exact .one ht (fun s => (a s).comp (h s))
  | add _ _ a b => rw [LinearMap.add_comp]; exact a.add b
  | smul _ c a => rw [LinearMap.smul_comp]; exact a.smul c

private theorem vanish_at (s t : R) (v : Fields J)
    (hl : Local (fieldMult J s) (fieldMult J t) T) (hv : fieldMult J s v = 0)
    (x : Point) (hx : eval x t ≠ 0) (j : J) : eval x (T v j) = 0 := by
  obtain ⟨n,hn⟩ := hl
  induction n generalizing T with
  | zero =>
    change T = 0 at hn
    rw [hn, LinearMap.zero_apply, Pi.zero_apply, map_zero]
  | succ n ih =>
    have r := ih (T := delta (fieldMult J s) (fieldMult J t) T) hn
    simp only [delta_apply, LinearMap.sub_apply, LinearMap.comp_apply, hv, map_zero,
      zero_sub, Pi.neg_apply, fieldMult_apply, map_neg, map_mul, neg_eq_zero] at r
    exact (mul_eq_zero.mp r).resolve_left hx

theorem separated [Fintype J] (a : GraphContact e T) {v w : Fields J}
    (h : GraphSeparated e v w) : pairing (T v) w = 0 := by
  induction a with
  | add _ _ a b =>
    rw [LinearMap.add_apply, map_add, LinearMap.add_apply, a, b, add_zero]
  | smul _ _ a =>
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, a, smul_zero]
  | @one t T ht hl =>
    rw [pairing_def]
    apply Finset.sum_eq_zero
    intro j _
    have hw : fieldMult J (translate (-t) (w j)) v = 0 := by
      funext i
      have p := congrArg (translate (-t)) (h t ht i j)
      rw [translate_mul, translate_translate, neg_add_cancel, translate_zero] at p
      rw [fieldMult_apply, mul_comm, p]
      rfl
    have g : T v j * w j = 0 := by
      apply eval_ext
      intro x
      rw [map_mul, map_zero]
      by_cases p : eval x (w j) = 0
      · rw [p, mul_zero]
      · have b := hl (translate (-t) (w j))
        rw [translate_translate, add_neg_cancel, translate_zero] at b
        rw [vanish_at _ _ _ b hw x p j, zero_mul]
    rw [g, map_zero]

#print axioms precomp
#print axioms separated
end GraphContact
end Wheeler
