import Std

/-!
Products of centered tests and the distribution of the decision masks.
An expectation is a normalized linear functional on observables. The
algebra does not need positivity. Edge indices may be of any type.
-/
open Lean.Grind Std
namespace Masks

variable {X E F : Type} [Field F]

structure Expect (X F : Type) [Field F] where
  eval : (X → F) → F
  one : eval (fun _ => 1) = 1
  linear : ∀ (a b : F) (f g : X → F),
    eval (fun x => a*f x + b*g x) = a*eval f + b*eval g

def product (g : E → X → F) : List E → X → F
  | [], _ => 1
  | i::s, x => g i x * product g s x

def coeff (a : E → F) : List E → F
  | [] => 1
  | i::s => a i * coeff a s

/-- Each edge can have different affine coefficients. The multiplier
f absorbs the factors already chosen when expanding the product. -/
theorem weighted (P : Expect X F) (g : E → X → F) (a c : E → F)
    (s : List E) (f : X → F)
    (moments : ∀ t : List E, t.Sublist s → t ≠ [] →
      P.eval (fun x => f x * product g t x) = 0) :
    P.eval (fun x => f x * product (fun i y => a i + c i * g i y) s x) =
      coeff a s * P.eval f := by
  induction s generalizing f with
  | nil => simp [product,coeff,Semiring.mul_one,Semiring.one_mul]
  | cons i s ih =>
    have first := ih f (fun t sub h => moments t (sub.cons i) h)
    have second := ih (fun x => f x * g i x) (by
      intro t sub _
      have m := moments (i::t) (sub.cons₂ i) (by simp)
      simpa only [product, Semiring.mul_assoc] using m)
    have z : P.eval (fun x => f x * g i x) = 0 := by
      have m := moments [i] ((List.nil_sublist s).cons₂ i) (by simp)
      simpa only [product,Semiring.mul_one] using m
    rw [z,Semiring.mul_zero] at second
    let v := product (fun i y => a i + c i * g i y) s
    have split : (fun x => f x * product (fun j y => a j + c j * g j y) (i::s) x) =
        (fun x => a i * (f x * v x) + c i * (f x * g i x * v x)) := by
      funext x
      change f x * ((a i + c i * g i x) * v x) = _
      grind
    rw [split, P.linear (a i) (c i) (fun x => f x * v x)
          (fun x => f x * g i x * v x)]
    unfold v
    rw [first,second,coeff]
    grind

/-- Taking on each edge either a binary mask or its complement recovers
the entire independent distribution from the centered moments. -/
theorem affine (P : Expect X F) (g : E → X → F) (a c : E → F)
    (s : List E)
    (moments : ∀ t : List E, t.Sublist s → t ≠ [] → P.eval (product g t) = 0) :
    P.eval (product (fun i y => a i + c i * g i y) s) = coeff a s := by
  have h := weighted P g a c s (fun _ => 1) (by
    intro t sub ht
    simpa only [Semiring.one_mul] using moments t sub ht)
  simpa only [Semiring.one_mul,P.one,Semiring.mul_one] using h

theorem resolved (P : Expect X F) (g W : E → X → F) (b : F) (s : List E)
    (mask : ∀ i x, W i x = b - b * g i x)
    (moments : ∀ t : List E, t.Sublist s → t ≠ [] → P.eval (product g t) = 0) :
    P.eval (product W s) = b ^ s.length := by
  have h : W = fun i y => b + (-b) * g i y := by
    funext i y
    rw [mask]
    grind
  have k : coeff (fun _ : E => b) s = b ^ s.length := by
    clear moments
    induction s with
    | nil => simp only [coeff,List.length_nil,Semiring.pow_zero]
    | cons _ t ih =>
      rw [coeff,ih,List.length_cons,Semiring.pow_succ]
      grind
  rw [h,affine P g (fun _ => b) (fun _ => -b) s moments,k]

#print axioms weighted
#print axioms affine
#print axioms resolved
end Masks
