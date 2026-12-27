import Formal.ClockLampOrbitRepair

/-!
All weights are strictly positive, sum to one and cancel
the clock frequencies exactly. The visited rows and the
correction can both precede any prescribed time.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past
variable {A B : Type} [Fintype A] [Fintype B] {a ε z : ℝ} {p : Pattern A (Fin 28)} {r : A → ℝ}
variable (R : Rule (fun i : ↥(beats a) => i.val) 1 B)
variable (p : Pattern A (Fin 28)) (r : A → ℝ)

theorem correction (ε : ℝ) {x : ℝ} (b : x ∈ beats a) (h : -x ∈ beats a) (n : x ≠ 0) :
    ∑ i, (LampOrbit.extra R p r ε i:ℂ) * rotation x (R.time i) =
      -(share ε:ℂ) * p.toDraw.avg (fun k => rotation x (r k)) := by
  have v := R.zero ⟨x,b⟩ ⟨0,mem_insert_self ..⟩ (fun e => n (congrArg Subtype.val e))
  simp only [sub_zero,one_mul] at v
  have m (i : B) : (LampOrbit.extra R p r ε i:ℂ) * rotation x (R.time i) =
      (R.prob i:ℂ) * rotation x (R.time i) -
      share ε * ((R.prob i:ℂ) * (LampOrbit.response p a r (R.time i):ℂ) * rotation x (R.time i)) := by
    unfold LampOrbit.extra
    push_cast
    ring
  simp only [m,sum_sub_distrib,v,← mul_sum,reproduces R p r b h,zero_sub,neg_mul]

def times := Sum.elim r R.time

def weights (ε : ℝ) := Sum.elim (fun k => share ε * p.prob k) (LampOrbit.extra R p r ε)

theorem exact_gap (h : a ≠ 0) (ε : ℝ) (g : labels) :
    ∑ i, (weights R p r ε i:ℂ) * rotation (gap a g) (times R r i) = 0 := by
  have f := correction R p r ε (mem_insert_of_mem (mem_union_left _
    (mem_image.mpr ⟨g,mem_univ _,rfl⟩))) (mem_insert_of_mem (mem_union_right _
    (mem_image.mpr ⟨g,mem_univ _,rfl⟩))) (FiniteDial.nonzero h g)
  rw [Fintype.sum_sum_type]
  simp only [weights,times,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul,mul_assoc,
    ← mul_sum,f,Draw.avg,neg_mul,add_neg_cancel]

def exactRule (h : a ≠ 0) (c : p.Complete) (d : Close p a ε r) (e : 0 < ε) :
    Rule levels a (A ⊕ B) where
  time := times R r
  prob := weights R p r ε
  positive := by
    rintro (i|i)
    · exact mul_pos (share_pos e) (p.positive i)
    exact positive R p r c d e i
  total := by
    simp only [Fintype.sum_sum_type,weights,Sum.elim_inl,Sum.elim_inr,← mul_sum,p.total,
      mul_one,remainder,add_sub_cancel]
  zero i j m := by
    obtain ⟨g,t|t⟩ := all_gaps a i j m
    · rw [← t]
      exact exact_gap R p r h ε g
    have y := congrArg (conj : ℂ → ℂ) (exact_gap R p r h ε g)
    simpa only [map_sum,map_mul,Complex.conj_ofReal,flip_time,t,neg_neg,map_zero] using y

end ClockNetwork.LampOrbit
