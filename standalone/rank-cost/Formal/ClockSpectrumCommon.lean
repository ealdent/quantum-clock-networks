import Formal.ClockSpectrumPenalty

/-!
All nine common constraints on a transported direction. Summation
recovers the same five-edge graph even off the history subspace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection Universal

def toll (r : ℝ) (l : Flags) := if Offset.start = l then r else if valid l then 0 else 1

theorem collect (r : ℝ) (l : Flags) (z a b c d e : ℂ) :
    (if Offset.start = l then (r:ℂ)*z else 0) + a+b+c+d+e +
        (if (false,false,true) = l then z else 0) +
        (if (false,true,true) = l then z else 0) +
        (if (true,false,true) = l then z else 0) =
      a+b+c+d+e+(toll r l:ℂ)*z := by
  rcases l with ⟨_|_,_|_,_|_⟩ <;> simp [toll,valid,Offset.start]
  ring

variable (A B : Family (ZMod d) X) (w : Device d X → ℂ) (p : Choice d) (l : Flags)
variable (r : ℝ) (g : Rate (initialState A B) w r)

include g
theorem common_form (v : Space d X → ℂ) :
    dot (gram (tests A B) (fiber A B w p l)) v =
      graphForm (fun m => dot (fiber A B w p m) v) l +
      (toll r l:ℂ) * dot (fiber A B w p l) v := by
  rw [← gram_sym,Offset.form]
  let f (u : Space d X → ℂ) (q : Choice d) := Offset.residual A B q (row u q)
  have t : dot (tests A B (fiber A B w p l)) (tests A B v) =
      ∑ q, ∑ j, dot (f (fiber A B w p l) q j) (f v q j) := by
    rw [dot,Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [t,sum_eq_single p]
  · obtain ⟨a,b,c,j,k⟩ := transitions A B p w
    rw [Apparatus.rule_sum]
    unfold f
    rw [root A B w p l v r g]
    simp only [Offset.residual]
    rw [wire A B w p l v _ _ (by decide) _ (first_exact _ _) a,
      wire A B w p l v _ _ (by decide) _ (second_exact _ _) b,
      wire A B w p l v _ _ (by decide) _ (first_exact _ _) c,
      wire A B w p l v _ _ (by decide) _ (second_exact _ _) j,
      wire A B w p l v _ _ (by decide) _ (write_unitary _).1 k,
      tax,tax,tax]
    exact collect ..
  · intro q _ e
    refine sum_eq_zero fun j _ => ?_
    have x : f (fiber A B w p l) q j = 0 := by
      cases j <;> simp [f,Offset.residual,slice,e,dot]
    rw [x]
    simp [dot]
  simp

theorem common :
    gram (tests A B) (fiber A B w p l) =
      graphForm (fiber A B w p) l + (toll r l:ℂ) • fiber A B w p l := by
  apply determine
  intro v
  rw [common_form A B w p l r g]
  have z (t : Prop) [Decidable t] (u : Space d X → ℂ) :
      dot (if t then u else 0) v = if t then dot u v else 0 := by
    split <;> simp [dot]
  simp only [graphForm,Universal.difference,dot_plus,z,dot_sub_l,dot_scale_l,
    Complex.conj_ofReal]

end ClockNetwork.Spectrum
