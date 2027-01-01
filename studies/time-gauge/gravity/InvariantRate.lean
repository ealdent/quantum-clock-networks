import InvariantControl

/-! # A common inverse-frequency estimate before and after sampling -/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ HJ.Oscillation Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 190000

def Decays (F : ℕ → Wave) : Prop :=
  ∃ b : Poly L, ∀ n z, ‖(F n).val z‖ ≤ eps n * Poly.ev (region.calculus.value z) b

namespace Decays

variable {F G : ℕ → Wave} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem sub (h : Decays F) (g : Decays G) : Decays (fun n => F n - G n) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨.add a b,fun n z => ?_⟩
  rw [Poly.ev_add,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (ha n z) (hb n z))

theorem add (h : Decays F) (g : Decays G) : Decays (fun n => F n + G n) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨.add a b,fun n z => ?_⟩
  rw [Poly.ev_add,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (ha n z) (hb n z))

theorem scale (h : Decays F) (c : ℂ) : Decays (fun n => c • F n) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨.mul (.lit ‖c‖) a,fun n z => ?_⟩
  change ‖c * (F n).val z‖ ≤ _
  rw [norm_mul,Poly.ev_mul,Poly.ev_lit,mul_left_comm (eps n)]
  exact mul_le_mul_of_nonneg_left (ha n z) (norm_nonneg _)

theorem of_bound (h : Majorized (fun k z => (eps k:ℂ) * (F k).val z)) :
    Decays (fun k => (eps k:ℂ)^2 • F k) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,fun n z => ?_⟩
  change ‖(eps n:ℂ)^2 * (F n).val z‖ ≤ _
  rw [sq,mul_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (eps_nonneg n)]
  exact mul_le_mul_of_nonneg_left (ha n z) (eps_nonneg n)

theorem of_bounded (h : Majorized (fun k z => (F k).val z)) :
    Decays (fun k => (eps k:ℂ)^2 • F k) :=
  of_bound (eps_bound.mul h)

theorem fixed (p : Wave) : Decays (fun k => (eps k:ℂ)^2 • p) :=
  of_bounded (Majorized.fixed p)

theorem point (h : Decays F) (z : Q) : Tendsto (fun k => (F k).val z) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => hb k z) ?_
  simpa only [zero_mul] using eps_tendsto.mul_const (Poly.ev (region.calculus.value z) b)

theorem strong_bound (h : Decays F) (s : Sampling μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖s.embed (F n)‖ ≤ eps n * C := by
  obtain ⟨b,hb⟩ := h
  refine ⟨‖s.embed (region.realWave b)‖, norm_nonneg _, fun n => ?_⟩
  have e : ‖(eps n:ℂ) • s.embed (region.realWave b)‖ =
      eps n * ‖s.embed (region.realWave b)‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (eps_nonneg n)]
  rw [← e]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [s.embed_ae (F n),s.embed_ae (region.realWave b),
    Lp.coeFn_smul (eps n:ℂ) (s.embed (region.realWave b))] with w h1 h2 h3
  rw [h1,h3,Pi.smul_apply,h2,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (eps_nonneg n)]
  refine (hb n _).trans (mul_le_mul_of_nonneg_left ?_ (eps_nonneg n))
  change _ ≤ ‖Domain.amp region.calculus.value b (.lit 0) (s.q w)‖
  rw [Domain.amp,Poly.ev_lit,Complex.ofReal_zero,mul_zero,add_zero,Complex.norm_real,
    Real.norm_eq_abs]
  exact le_abs_self _

theorem strong (h : Decays F) (s : Sampling μ) :
    Tendsto (fun n => s.embed (F n)) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := h.strong_bound s
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) hC ?_
  simpa only [zero_mul] using eps_tendsto.mul_const C

#print axioms of_bound
#print axioms point
#print axioms strong_bound
#print axioms strong
end Decays
end ADM.Quantum.Invariant
