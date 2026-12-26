import Formal.ClockOffsetControl

/-!
Trace out the banks. A completed comparison records x-y.
Every one of the five allowed flag words has the same
conditional weight. Invalid words have weight zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (φ ψ : Source d)
variable (p : Choice d) (l : Flags) (m : ZMod d)

def event (u : Space d X → ℂ) (p : Choice d) (l : Flags) (m : ZMod d) :=
  weight (fun z : X × X => u (p,l,z,m))

theorem signal_label (s j : ZMod d) :
    weight (fun z => signal A B s j (z,m)) = if j=m then 1 else 0 := by
  have h : weight ((offsets A B).vec s) = 1 := by
    apply Complex.ofReal_injective
    rw [← dot_self,Family.orth,if_pos rfl,Complex.ofReal_one]
  by_cases e : j=m
  · simp only [signal,attach,Meter.ket,if_pos e,mul_one]; exact h
  simp [signal,attach,Meter.ket,e,weight]

theorem answer_label :
    weight (fun z => answer A B p l (z,m)) = if valid l ∧ record p l = m then 1 else 0 := by
  by_cases h : valid l
  · simp only [answer,if_true,h,true_and,signal_label]
  simp [answer,h,weight]

theorem readout :
    event (prepare A B φ ψ) p l m =
    if valid l ∧ record p l = m then Complex.normSq (φ p.1)*Complex.normSq (ψ p.2)/5 else 0 := by
  let z := inputs φ ψ
  change weight (fun v => row (encode A B z) p l (v,m)) = _
  have h (c : ℂ) (w : Device d X → ℂ) :
      weight (fun v => (c • w) (v,m)) = Complex.normSq c * weight (fun v => w (v,m)) := by
    simp only [weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum]
  simp only [solution,h,answer_label,map_mul,z,inputs,pairWave,amp_unit]
  split <;> push_cast <;> ring

def observed (u : Space d X → ℂ) (y m : ZMod d) := ∑ x, event u (x,y) stored m
def receipt (u : Space d X → ℂ) (m : ZMod d) := ∑ y, observed u y m

theorem reading (y : ZMod d) :
    observed (prepare A B φ ψ) y m =
      Complex.normSq (φ (m+y)) * Complex.normSq (ψ y) / 5 := by
  rw [observed,sum_eq_single (m+y)]
  · simp [readout,stored,record,valid]
  · intro x _ e
    simp [readout,stored,record,valid,sub_eq_iff_eq_add,e]
  simp

end ClockNetwork.Offset
