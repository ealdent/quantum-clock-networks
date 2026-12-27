import Formal.ClockLampOrbitStability

/-!
The retained mass gives a quantitative lower bound for the
whole measurement. The correction rows may only help.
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
variable (u v : Fin 5 → ℂ)

def value (a : ℝ) (t : ℝ) := LampOrbit.signal u v (LampLimit.dial levels a t)

theorem nonneg (a t : ℝ) : 0 ≤ value u v a t :=
  div_nonneg (abs_nonneg _) (by norm_num)

theorem score (D : Rule levels a A) :
    advantage (restrict D) u v = ∑ i, D.prob i * value u v a (D.time i) := by
  simp only [value,LampOrbit.signal,← mul_div_assoc,← sum_div]
  rfl

theorem stability (d : Close p a ε r) :
    LampOrbit.gain p u v ≤ p.toDraw.real (fun k => value u v a (r k)) +
      ε * (cost u ^ 2 + cost v ^ 2) := by
  let y := ε * (cost u ^ 2 + cost v ^ 2)
  have b (k : A) : LampOrbit.signal u v (p.z k) ≤ value u v a (r k) + y := by
    exact loss u v (x:=LampLimit.dial levels a (r k)) (fun i => mod_one _ _)
      (fun i => by simp [Complex.norm_def,p.unit]) (d k)
  calc
    _ ≤ ∑ k, p.prob k * (value u v a (r k)+y) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (b k) (p.positive k).le
    _ = _ := by simp only [mul_add (p.prob _),sum_add_distrib,← sum_mul,p.total,one_mul]; rfl

variable (R : Rule (fun i : ↥(beats a) => i.val) 1 B)

theorem retained (h : a ≠ 0) (c : p.Complete) (d : Close p a ε r) (e : 0 < ε) :
    share ε * p.toDraw.real (fun k => value u v a (r k)) ≤
      advantage (restrict (exactRule R p r h c d e)) u v := by
  rw [score,Fintype.sum_sum_type]
  apply le_add_of_le_of_nonneg
  · simp only [exactRule,weights,times,Sum.elim_inl,mul_assoc,← mul_sum,Draw.real,le_refl]
  exact sum_nonneg fun k _ => mul_nonneg ((exactRule R p r h c d e).positive _).le (nonneg _ _ _ _)

end ClockNetwork.LampOrbit
