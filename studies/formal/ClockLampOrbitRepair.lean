import Formal.ClockLampOrbitBudget

/-!
The correction reproduces each complex moment of the visited
rows, including the constant. Subtract its scaled value from
a fixed, complete, earlier measurement.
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

def share (ε : ℝ) := 1/(1+1491*ε)

def extra (ε : ℝ) (i : B) := R.prob i * (1 - share ε * LampOrbit.response p a r (R.time i))

theorem share_pos (b : 0 < ε) : 0 < share ε := by unfold share; positivity

theorem positive (c : p.Complete) (d : Close p a ε r) (e : 0 < ε) (i : B) :
    0 < LampOrbit.extra R p r ε i := by
  apply mul_pos (R.positive i)
  apply sub_pos.mpr
  apply (mul_le_mul_of_nonneg_left (LampOrbit.envelope c d e _) (share_pos e).le).trans_lt
  rw [share,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

theorem reproduces {x : ℝ} (b : x ∈ beats a) (h : -x ∈ beats a) :
    ∑ i, (R.prob i:ℂ) * (LampOrbit.response p a r (R.time i):ℂ) * rotation x (R.time i) =
      p.toDraw.avg (fun k => rotation x (r k)) := by
  simp only [LampOrbit.response,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
  rw [sum_comm,Draw.avg]
  refine sum_congr rfl fun k _ => ?_
  rw [← real_reproduce R b h (r k),mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem remainder (ε : ℝ) : ∑ i, LampOrbit.extra R p r ε i = 1 - share ε := by
  have o : 0 ∈ beats a := mem_insert_self ..
  have e := reproduces R p r o (by rwa [neg_zero])
  simp only [rotation,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,Draw.const,
    ← Complex.ofReal_mul,← Complex.ofReal_sum] at e
  have j : ∑ i, R.prob i * LampOrbit.response p a r (R.time i) = 1 :=
    Complex.ofReal_injective (e.trans Complex.ofReal_one.symm)
  simp only [LampOrbit.extra,mul_sub,mul_one,mul_left_comm (R.prob _) (share ε),
    sum_sub_distrib,R.total,← mul_sum,j]

end ClockNetwork.LampOrbit
