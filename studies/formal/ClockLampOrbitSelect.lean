import Formal.ClockLampOrbitSparse

/-!
The 372 complex gap equations and one normalization allow
at most 745 surviving labels. The reduction works for every
real reward function of the recorded time.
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

def features (a t : ℝ) : (↥labels → ℂ) × ℝ := (FiniteDial.point (gap a) t,1)

theorem dimension : Module.finrank ℝ ((↥labels → ℂ) × ℝ) = 745 := by
  rw [Module.finrank_prod,Module.finrank_pi_fintype ℝ (M:=fun _ : ↥labels => ℂ)]
  have t : labels.card = 372 := by simpa using FiniteDial.count
  simp [Complex.finrank_real_complex,t]

theorem sparse_rule (D : Rule levels a A) (f : ℝ → ℝ) :
    ∃ (B : Type) (_ : Fintype B) (T : Rule levels a B),
      Function.Injective T.time ∧ (∀ i, T.time i ∈ Set.range D.time) ∧
      Fintype.card B ≤ 745 ∧ (∑ i, D.prob i*f (D.time i)) ≤ ∑ i, T.prob i*f (T.time i) := by
  let x := fun i => LampOrbit.features a (D.time i)
  obtain ⟨B,y,k,w,h,p,m,g⟩ := sparse _ x (fun _ => rfl) (fun i => f (D.time i)) D.prob
    D.positive le_rfl
  have l := h.fintype_card_le_finrank.trans_eq dimension
  have d := congrArg Prod.snd m
  simp only [Prod.snd_sum,Prod.smul_snd,x,LampOrbit.features,smul_eq_mul,mul_one,D.total] at d
  have s (j : labels) : ∑ i, (w i:ℂ) * rotation (gap a j) (D.time (k i)) = 0 := by
    have z := congrFun (congrArg Prod.fst m) j
    simp only [Prod.fst_sum,Prod.smul_fst,sum_apply,Pi.smul_apply,Complex.real_smul,
      x,LampOrbit.features,FiniteDial.point] at z
    exact z.trans (D.zero _ _ (ne_of_gt (mem_filter.mp (mem_sdiff.mp j.property).1).2))
  have b (i j : Fin 28) (n : i ≠ j) :
      ∑ t, (w t:ℂ) * rotation (a*(levels i-levels j)) (D.time (k t)) = 0 := by
    obtain ⟨u,t|t⟩ := all_gaps a i j n
    · rw [← t]
      exact s u
    simpa only [map_sum,map_mul,Complex.conj_ofReal,flip_time,t,neg_neg,map_zero] using
      congrArg (conj : ℂ → ℂ) (s u)
  exact ⟨B,y,⟨fun i => D.time (k i),w,p,d,b⟩,
    fun _ _ t => h.injective (congrArg (LampOrbit.features a) t),
    fun i => Set.mem_range_self _,l,g⟩

end ClockNetwork.LampOrbit
