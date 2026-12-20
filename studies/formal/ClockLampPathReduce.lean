import Formal.ClockLampPathTradeoff

/-!
One additional real feature suffices for a balanced pair of
cutoffs. Preserve that feature exactly and improve a second
linear reward while eliminating redundant columns.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}

open scoped ComplexConjugate

def columns (f : ℝ → ℝ) (a t : ℝ) :
    (((↥labels → ℂ) × ℝ) × ℝ) := ((FiniteDial.point (gap a) t,f t),1)

theorem dimension : Module.finrank ℝ (((↥labels → ℂ) × ℝ) × ℝ) = 746 := by
  rw [Module.finrank_prod,LampOrbit.dimension]
  simp

def meanAt (D : Rule levels a A) (f : ℝ → ℝ) := ∑ i, D.prob i * f (D.time i)

theorem reduce (D : Rule levels a A) (f r : ℝ → ℝ) :
    ∃ (J : Type) (_ : Fintype J) (T : Rule levels a J),
      Function.Injective T.time ∧ (∀ i, T.time i ∈ Set.range D.time) ∧ Fintype.card J ≤ 746 ∧
      meanAt T f = meanAt D f ∧ meanAt D r ≤ meanAt T r := by
  let x := fun i => columns f a (D.time i)
  obtain ⟨J,y,k,w,h,p,m,g⟩ := sparse _ x (fun _ => rfl) (fun i => r (D.time i)) D.prob
    D.positive le_rfl
  have l := h.fintype_card_le_finrank.trans_eq LampPath.dimension
  have d := congrArg Prod.snd m
  have u := congrArg (fun a => a.1.2) m
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_snd,Prod.smul_fst,x,columns,
    smul_eq_mul,mul_one,D.total] at d u
  have s (j : labels) : ∑ i, (w i:ℂ) * rotation (gap a j) (D.time (k i)) = 0 := by
    have z := congrFun (congrArg (fun l => l.1.1) m) j
    simp only [Prod.fst_sum,Prod.smul_fst,sum_apply,Pi.smul_apply,Complex.real_smul,
      x,columns,FiniteDial.point] at z
    exact z.trans (D.zero _ _ (ne_of_gt (mem_filter.mp (mem_sdiff.mp j.property).1).2))
  have b (i j : Fin 28) (n : i ≠ j) :
      ∑ t, (w t:ℂ) * rotation (a*(levels i-levels j)) (D.time (k t)) = 0 := by
    obtain ⟨v,t|t⟩ := all_gaps a i j n
    · rw [← t]
      exact s v
    simpa only [map_sum,map_mul,Complex.conj_ofReal,flip_time,t,neg_neg,map_zero] using
      congrArg (conj : ℂ → ℂ) (s v)
  exact ⟨J,y,⟨fun i => D.time (k i),w,p,d,b⟩,
    fun _ _ t => h.injective (congrArg (columns f a) t),
    fun i => Set.mem_range_self _,l,u,g⟩

end ClockNetwork.LampPath
