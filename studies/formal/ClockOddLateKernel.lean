import Formal.ClockOddFlipQubit

/-!
Prescribe any distinct nodes. A nonzero linear dependence annihilates their first d minus one powers. Its next moment cannot vanish, and every coefficient is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First)
open UnitaryClock (Model)
open Filter Topology
variable {X : Type} [Fintype X] {p q f g c r : X → ℝ}
variable {d m k n j : ℕ} {t a b : ℝ}

structure Kernel (c g : X → ℝ) (k : ℕ) : Prop where
  short : ∀ j < k, OddLag.moment c g j = 0
  long : OddLag.moment c g k ≠ 0

theorem unique (h : Function.Injective g)
    (e : ∀ j < (OddLag.active c g).card, OddLag.moment c g j = 0) (i : X) : c i = 0 := by
  simpa [sum_filter,h.eq_iff] using OddLag.isolate e (g i)

theorem kernel (b : Fintype.card X = k+1) (h : Function.Injective g) :
    ∃ c, Kernel c g k := by
  let v := fun i (j : Fin k) => g i ^ j.val
  have t : ¬ LinearIndependent ℝ v := by
    intro o
    have y := o.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin,b] at y
    omega
  obtain ⟨c,w,i,e⟩ := Fintype.not_linearIndependent_iff.mp t
  have a (j : ℕ) (z : j < k) : OddLag.moment c g j = 0 := by
    have q := congrFun w ⟨j,z⟩
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v] using q
  refine ⟨c,a,fun p => e (unique h ?_ i)⟩
  intro j r
  have l := OddLag.size c g
  rcases lt_or_eq_of_le (show j ≤ k by omega) with t|t
  · exact a j t
  exact t.symm ▸ p

theorem full (b : Fintype.card X = k+1) (h : Function.Injective g) (a : Kernel c g k)
    (i : X) : c i ≠ 0 := by
  intro e
  have r : (OddLag.active c g).card ≤ k := by
    have q : (univ.filter fun z => c z ≠ 0) ⊆ univ.erase i := by
      intro z w
      exact mem_erase.mpr ⟨by rintro rfl;exact (mem_filter.mp w).2 e,mem_univ z⟩
    refine card_image_le.trans ((card_le_card q).trans ?_)
    rw [card_erase_of_mem (mem_univ _),card_univ,b]
    omega
  have z := unique h (fun j m => a.short j (lt_of_lt_of_le m r))
  exact a.long (by simp only [OddLag.moment,z,zero_mul,sum_const_zero])

end ClockNetwork.OddLate
