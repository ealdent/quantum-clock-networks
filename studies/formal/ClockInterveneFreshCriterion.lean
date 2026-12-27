import Formal.ClockInterveneFreshProcess
import Formal.ClockInterveneDependence

/-! One neutral entangled pair tests independence against every spectator. Count the least environment for a pure dilation, even without a prescribed measurement basis. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Renew
open Bridge
variable {I J D L : Type}
variable [Fintype I] [Nonempty I] [Fintype D]

theorem witness (V : Send I I D) :
    good V (outer wavePair) ↔ uniform V := by
  have r (i j : I) : right (outer wavePair) i j = (Fintype.card I:ℂ)⁻¹ * diagOne i j := by
    simp [right,outer,wavePair,apply_ite (starRingEnd ℂ),diagOne,ite_mul,norm_amp,eq_comm]
  have t (q i j : I) : run V (outer wavePair) (q,i) (q,j) =
      (Fintype.card I:ℂ)⁻¹ * ∑ d, V i q d * conj (V j q d) := by
    simp [entry,outer,wavePair,apply_ite (starRingEnd ℂ),ite_mul,mul_ite,norm_amp]
  refine ⟨?_,fun h => every h _⟩
  intro h q i j
  have k := h q i j
  rw [r,t] at k
  exact mul_left_cancel₀ (inv_ne_zero card_posC) k

theorem criterion (V : Send I I D) :
    (∀ (Y : Type) [Fintype Y] (R : Table (I × Y)), State R →
      Invariant (fun _ => 0) R → good V R) ↔ uniform V := by
  refine ⟨fun h => (witness V).mp (h I _ pair_valid (fun _ _ e => (e rfl).elim)),
    fun h _ _ R _ _ => every h R⟩

theorem independent {V : Send I I D} (h : uniform V) (q : I) :
    LinearIndependent ℂ (fun i => V i q) := by
  by_contra b
  obtain ⟨a,u,i,z⟩ := Fintype.not_linearIndependent_iff.mp b
  have g : ∑ d, (∑ j, a j * V j q d) * conj (V i q d) = 0 := by
    refine sum_eq_zero fun d _ => ?_
    have k := congrFun u d
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at k
    rw [k,zero_mul]
  simp only [sum_mul,mul_assoc] at g
  rw [sum_comm] at g
  simp only [← mul_sum,h q] at g
  simp [diagOne,z] at g

theorem cost {V : Send I I D} (h : uniform V) : Fintype.card I ≤ Fintype.card D := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have c := (independent h i).fintype_card_le_finrank
  rwa [Module.finrank_pi] at c

/-- If the environment cannot absorb any energy and the switch
energy varies with the setting, uniform renewal is impossible. -/
theorem flat_law {V : Send I I D} (h : uniform V) {H : I → ℝ}
    (v : Conserves H H 0 V) (i j : I) : H i = H j := by
  by_contra k
  have b (d : D) : V i j d = 0 := by
    by_contra b
    exact k (by simpa using v i j d b)
  have g := h j i i
  simp [b,diagOne] at g
  exact card_posC (I := I) g.symm
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
