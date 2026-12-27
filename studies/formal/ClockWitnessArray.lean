import Formal.ClockWitnessDistribution

/-!
A concrete pure state in the three clock spaces. The
selected energy grid contains its entire norm. The pair
agreement equals the sum of squared readback amplitudes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (C : Family (ZMod d) Y) (v : ZMod d → ℝ)
def array := bundle (grid A B) (fun z => strip C v z.1 z.2)
def resource (v : ZMod d → ℝ) := ∑ q, (capacity q)⁻¹ * v q ^ 2

theorem array_entry (q i : ZMod d) :
    entries A B (array A B C v) q i = strip C v i (i-q) := by
  rw [entries,array,extracted]

theorem array_weight : weight (array A B C v) = resource v := by
  rw [array,bundle_mass,Fintype.sum_prod_type,group,resource]
  exact sum_congr rfl fun q _ => strip_weight C v q

theorem array_pop : population A B (array A B C v) = weight (array A B C v) := by
  rw [sum_mass,array_weight]
  simp only [sectionMass,array_entry,strip_weight,resource]

theorem array_component (q : ZMod d) :
    change (tags A B (array A B C v)) q = (v q:ℂ) • C.vec (translate q) := by
  simp only [readback,array_entry,uniform_amplitude]

theorem array_agreement : success A B (array A B C v) = ∑ q, v q ^ 2 := by
  rw [success_eq,array_pop,sub_self,zero_div,add_zero,← fourier_mass,mass]
  refine sum_congr rfl fun q _ => ?_
  have e : weight (C.vec (translate q)) = 1 := by
    apply Complex.ofReal_injective
    rw [← dot_self,C.orth,if_pos rfl,Complex.ofReal_one]
  simp only [array_component,weight,Pi.smul_apply,smul_eq_mul,map_mul,
    Complex.normSq_ofReal,← mul_sum]
  rw [show ∑ y, Complex.normSq (C.vec (translate q) y) = 1 from e,mul_one,sq]

end ClockNetwork.Witness
