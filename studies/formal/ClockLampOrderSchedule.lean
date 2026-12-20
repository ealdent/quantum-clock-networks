import Formal.ClockLampOrderReduce

/-!
The time order can be chosen independently of the target phases.
An exact clock rule retains the common weight fraction 1/(1+1491ε).
It needs at most 745 corrective outcomes, placed arbitrarily early.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrder
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past LampOrbit
variable {A B : Type} [Fintype A] [Fintype B] {a ε z : ℝ} {p : Pattern A (Fin 28)} {r : A → ℝ}

def main (D : Rule levels a (A ⊕ B)) (k : A) := D.time (.inl k)

structure Copy (p : Pattern A (Fin 28)) (ε : ℝ) (D : Rule levels a (A ⊕ B)) : Prop where
  approx : Close p a ε (main D)
  mass : ∀ k, D.prob (.inl k) = LampOrbit.share ε*p.prob k
  size : Fintype.card B ≤ 745
  distinct : Function.Injective (fun i => D.time (.inr i))

theorem schedule (h : a ≠ 0) (c : p.Complete) (g : Reachable a p)
    (b : 0 < ε) (o : A → ℕ) (z : ℝ) {d : ℝ} (e : 0 ≤ d) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Rule levels a (A ⊕ Y)), Copy p ε D ∧
      (∀ i, D.time i < z) ∧ Ordered o d (main D) ∧
      ∀ i k, D.time (.inr i) + d < main D k := by
  obtain ⟨t,m,n,x⟩ := revisit g b o z e
  obtain ⟨w,l⟩ := (Set.finite_range t).bddBelow
  obtain ⟨B,u,R,r'⟩ := ancient (beats a) (min z (w-d))
  have v : 0 < ∑ i, LampOrbit.extra R p t ε i := by
    rw [remainder,sub_pos,LampOrbit.share,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨Y,y,D,r,q,s,i,j⟩ := reduce (exactRule R p t h c x b) v
  have k : main D = t := funext r
  have early (i : Y) : D.time (.inr i) < min z (w-d) := by
    obtain ⟨a',l'⟩ := j i
    exact l'.trans_lt (r' a')
  refine ⟨Y,y,D,⟨by rwa [k],q,s,i⟩,?_,by rwa [k],?_⟩
  · rintro (i|i)
    · exact (congrFun k i).trans_lt (m i)
    exact (early i).trans_le (min_le_left ..)
  intro i j
  rw [k]
  exact (lt_sub_iff_add_lt.mp ((early i).trans_le (min_le_right ..))).trans_le
    (l (Set.mem_range_self j))

end ClockNetwork.LampOrder
