import HJQuantum
import HJRadius
import Mathlib.Analysis.Complex.RealDeriv

/-! # Ordinary second variations of the wave amplitudes

For each coefficient we use a genuine first derivative at every
configuration and the derivative of that first derivative at the
background. No infinite series is differentiated.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000

def line (z : Q) (w : Fields J) (t : ℝ) := region.calculus.vary z w t
theorem line_zero (z : Q) (w : Fields J) : line z w 0 = z := region.calculus.start z w

def firstAt (p : Q → ℂ) (w : Fields J) (z : Q) :=
  deriv (fun t : ℝ => p (line z w t)) 0

def secondAt (p : Q → ℂ) (v w : Fields J) :=
  firstAt (firstAt p w) v background

/-- Stationary at the background with specified value and Hessian. -/
structure Jet (p : Q → ℂ) (v w : Fields J) (b h : ℂ) : Prop where
  value : p background = b
  first : ∀ z, HasDerivAt (fun t => p (line z w t)) (firstAt p w z) 0
  critical : firstAt p w background = 0
  along : HasDerivAt (fun t => p (line background v t)) 0 0
  second : HasDerivAt (fun t => firstAt p w (line background v t)) h 0

namespace Jet
variable {p q : Q → ℂ} {v w : Fields J} {b h d j : ℂ}

theorem mkOf (f : Q → ℂ) (hv : p background = b)
    (hf : ∀ z, HasDerivAt (fun t => p (line z w t)) (f z) 0)
    (hc : f background = 0) (ha : HasDerivAt (fun t => p (line background v t)) 0 0)
    (hs : HasDerivAt (fun t => f (line background v t)) h 0) :
    Jet p v w b h := by
  have he : firstAt p w = f := funext fun z => (hf z).deriv
  exact ⟨hv, he.symm ▸ hf, by rw [he, hc], ha, by rw [he]; exact hs⟩

theorem second_value (hp : Jet p v w b h) : secondAt p v w = h := hp.second.deriv

theorem const (b : ℂ) (v w : Fields J) : Jet (fun _ => b) v w b 0 :=
  mkOf (fun _ => 0) rfl (fun _ => hasDerivAt_const _ b) rfl
    (hasDerivAt_const _ b) (hasDerivAt_const _ 0)

theorem add (hp : Jet p v w b h) (hq : Jet q v w d j) :
    Jet (fun z => p z + q z) v w (b+d) (h+j) := by
  refine mkOf (fun z => firstAt p w z + firstAt q w z) (by rw [hp.value, hq.value])
    (fun z => (hp.first z).add (hq.first z)) ?_ ?_ (hp.second.add hq.second)
  · simp only [hp.critical, hq.critical, add_zero]
  · simpa only [add_zero] using hp.along.add hq.along

theorem mul (hp : Jet p v w b h) (hq : Jet q v w d j) :
    Jet (fun z => p z * q z) v w (b*d) (h*d + b*j) := by
  refine mkOf (fun z => firstAt p w z * q z + p z * firstAt q w z)
    (by rw [hp.value,hq.value]) ?_ ?_ ?_ ?_
  · intro z
    simpa only [line_zero] using (hp.first z).mul (hq.first z)
  · simp only [hp.critical, hq.critical, zero_mul, mul_zero, zero_add]
  · simpa only [zero_mul, mul_zero, zero_add] using hp.along.mul hq.along
  · simpa only [line_zero, hp.value, hq.value, zero_mul, mul_zero, zero_add, add_zero]
      using (hp.second.mul hq.along).add (hp.along.mul hq.second)

theorem scale (hp : Jet p v w b h) (a : ℂ) :
    Jet (fun z => a * p z) v w (a*b) (a*h) := by
  simpa only [zero_mul, zero_add] using (const a v w).mul hp

theorem sum {ι : Type} (s : Finset ι) (F : ι → Q → ℂ) (B D : ι → ℂ)
    (hf : ∀ i ∈ s, Jet (F i) v w (B i) (D i)) :
    Jet (fun z => ∑ i ∈ s, F i z) v w (∑ i ∈ s, B i) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0 v w
  | @insert a s he ih =>
    simp only [Finset.sum_insert he]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem local_jet (a : Integrated) (ha : a.val background = 0)
    (hm : momentumAt background a = 0) (v w : Fields J) :
    Jet (fun z => (a.val z : ℂ)) v w 0
      (region.calculus.pair (hessianAt background a v) w : ℂ) := by
  refine mkOf (fun z => (region.calculus.pair (momentumAt z a) w : ℂ))
    (by rw [ha, Complex.ofReal_zero]) (fun z => (momentumAt_deriv z a w).ofReal_comp)
    ?_ ?_ (hessianAt_deriv background a v w).ofReal_comp
  · simp only [hm, map_zero, LinearMap.zero_apply, Complex.ofReal_zero]
  · simpa only [hm, map_zero, LinearMap.zero_apply, Complex.ofReal_zero] using
      (momentumAt_deriv background a v).ofReal_comp

#print axioms second_value
#print axioms mul
#print axioms sum
#print axioms local_jet
end Jet
end ADM.Quantum.HJ
