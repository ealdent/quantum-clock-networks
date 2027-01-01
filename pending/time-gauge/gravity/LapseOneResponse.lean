import LapseOneRayJet
import LapseOneOrder

/-! # From the spatial order to polynomial bounds on the velocity -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
open Torus TorusSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {a d : Ω → ℝ} {l p : R} {c : ℝ}

open Quantum.JetWard.Regulated (Jets jet)
open Quantum.Motion (L L_mono L_sq L_one L_smul)
variable {A : Ω → R →ₗ[ℝ] ℝ}
open Quantum.JetWard.Regulated (jet_smul)
theorem Bounded.estimate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : R →ₗ[ℝ] E} {P : ℕ → R} {m : ℕ} (h : Bounded T m) (hp : JetGrowth P m) :
    Growth (fun n => T (P n)) m := by
  obtain ⟨δ,B,hδ,hb,hT⟩ := h
  obtain ⟨C,hc,hC⟩ := hp
  refine ⟨B*C/δ,by positivity,fun n => ?_⟩
  let D := C * ((n:ℝ)+1)^m
  have hd : 0 < D := by unfold D; positivity
  let r := δ/D
  have hr : 0 < r := div_pos hδ hd
  have he : Jets m δ (r • P n) := by
    intro k hk x
    rw [jet_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (hC n k hk x) hr.le).trans_eq
      (div_mul_cancel₀ _ hd.ne')
  have hn := hT _ he
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hn
  apply le_of_mul_le_mul_left _ hr
  refine hn.trans_eq ?_
  unfold r D
  field_simp

def Small (P : ℕ → R) := ∀ n x, |eval x (P n)| ≤ 1

theorem velocity_growth {P : ℕ → R} {m : ℕ} (h : Readout s A)
    (hb : Bounded (hitMap h l) m) (hp : JetGrowth P m) (he : Small P) :
    Growth (fun n => s.velocity l (P n)) m := by
  obtain ⟨C,hc,hC⟩ := hb.estimate hp
  refine ⟨C + ‖s.H l s.ψ‖,by positivity,fun n => ?_⟩
  have hx : ‖s.base l (P n)‖ ≤ ‖s.H l s.ψ‖ := by
    simpa only [one_mul] using h.norm (s.H l s.ψ) zero_le_one (he n)
  change ‖s.velocity l (P n)‖ ≤ (C + ‖s.H l s.ψ‖) * ((n:ℝ)+1)^m
  rw [Study.velocity,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hC n)
    (hx.trans (le_mul_of_one_le_right (norm_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_left (by positivity))))))

theorem window_small {e : R} {P : ℕ → R} (hp : Small P)
    (he : ∀ x, |eval x e| ≤ 1) : Small (fun n => P n * e) := by
  intro n x
  rw [map_mul,abs_mul]
  exact mul_le_one₀ (hp _ _) (abs_nonneg _) (he _)
#print axioms Bounded.estimate
#print axioms velocity_growth
#print axioms window_small

end ADM.LapseShell.One
