import Formal.ClockLampFrameTarget

/-!
Either sign of the normalized matrix defines realizable
phase correlations. Each sign takes just two outcomes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable (u v : Fin 3 → ℂ) (h : Balanced u v)
include h

theorem signs {t : ℝ} (m : t^2 * area u v = 1) :
    ∃ p : Pattern Bool (Fin 3), Fits u v p t := by
  let a := (t:ℂ)*conj (delta u v 1 2)
  let b := (t:ℂ)*conj (delta u v 2 0)
  let c := (t:ℂ)*conj (delta u v 0 1)
  have l : Complex.normSq a + Complex.normSq b + Complex.normSq c = 1 := by
    simp only [a,b,c,Complex.normSq_mul,Complex.normSq_conj,Complex.normSq_ofReal,
      ← mul_add,← pow_two,length u v h,m]
  have r : (a*b*c).re = 0 := by
    have j : a*b*c = ((t^3:ℝ):ℂ) * conj (delta u v 1 2 * delta u v 2 0 * delta u v 0 1) := by
      simp only [a,b,c,map_mul,Complex.ofReal_pow]
      ring
    rw [j,Complex.re_ofReal_mul,Complex.conj_re,cyclic u v h,mul_zero]
  obtain ⟨q,z,w,g,k,f,j,e⟩ := factor l r
  let p : Pattern Bool (Fin 3) :=
    ⟨q,fun i => ![1,z i,w i],fun i y => by fin_cases y <;> simp [g,k]⟩
  have x : p.corr 1 2 = a := e
  have y : p.corr 2 0 = b := by
    change q.avg (fun i => w i * conj (1:ℂ)) = b
    simpa using j
  have d : p.corr 0 1 = c := by
    change q.avg (fun i => 1 * conj (z i)) = c
    simp only [one_mul,Draw.star,f,starRingEnd_self_apply]
  refine ⟨p,?_⟩
  intro i l' n
  fin_cases i <;> fin_cases l' <;> first
    | exact d
    | exact x
    | exact y
    | exact reflects _ _ _ _ d
    | exact reflects _ _ _ _ x
    | exact reflects _ _ _ _ y
    | exact (n rfl).elim

end ClockNetwork.LampFrame
