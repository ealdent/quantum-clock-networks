import TensorCubicEdgeLower

/-! # Distinct times cannot cancel the first nonzero boundary height -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Edge
open Scan
variable {r : ℝ}

theorem orient (e : Catalog) (g : Triad)
    (hx : (frequencies g).sum / 10 ≤ (frequencies g).x)
    (hy : (frequencies g).sum / 10 ≤ (frequencies g).y)
    (hz : (frequencies g).sum / 10 ≤ (frequencies g).z) :
    Comparable (frequencies (Burst.orient e g).val) ∧ V (Burst.orient e g).val = V g := by
  rw [Burst.orient]
  split
  · exact ⟨⟨discrete _,hx,hy,hz⟩,rfl⟩
  · have he : (frequencies (Burst.swap g)).sum = (frequencies g).sum := by
      simp only [frequencies,Triple.sum,Burst.swap,add_comm (siteK g.b) (siteK g.a)]
    refine ⟨⟨discrete _,?_,?_,?_⟩,?_⟩
    · rw [he]; exact hy
    · rw [he]; exact hx
    · rw [he]; exact hz
    · simp only [V,Burst.swap,vertex]
      ring

theorem floor (g : Triad) {n : ℕ} (hn : n < 3) {δ : ℝ} (hδ : 0 < δ)
    (hv : (1/200:ℝ) * (frequencies g).sum^2 ≤ |V g|)
    (hr : δ/2 * (frequencies g).prod ≤ ‖rest s t c f n (frequencies g)‖ * (frequencies g).sum) :
    (strength c / 200) * (δ/2) / (frequencies g).sum^3 ≤ ‖corrected s t c f n g‖ := by
  let T := frequencies g
  have hu := (discrete g).sum
  have hs := T.positive
  rw [corrected,norm_mul,remainder,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (frequencies g).positive]
  calc
    _ ≤ (‖gain c g‖ * T.prod) * (δ/2) / T.sum^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (gain_lower c g hv)
        (by positivity)) (by positivity)
    _ = ‖gain c g‖ * (δ/2 * T.prod) / T.sum^3 := by ring
    _ ≤ ‖gain c g‖ * (‖rest s t c f n T‖ * T.sum) / T.sum^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) (by positivity)
    _ ≤ ‖gain c g‖ * (‖rest s t c f n T‖ * T.sum) / T.sum^(n+1) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hu hn)
    _ = _ := by
      change _ = ‖gain c g‖ * (‖rest s t c f n T‖ / T.sum^n)
      rw [pow_succ]
      field_simp

theorem obstruct (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (e : Catalog) (hst : s ≠ t)
    {n : ℕ} (hn : n < 3) (h : height c f n 3 t ≠ 0 ∨ height c f n 3 s ≠ 0) :
    ¬ Summable (fun g => ‖terms e s t c f n g‖^2) := by
  obtain ⟨δ,hδ,test⟩ := Shell.phase_test e c s t ((Scan.strict c).injective.ne hst) _ _ h
  obtain ⟨R,b⟩ := lower_rest hf hc s t n hδ
  have hp := strength_pos hc
  apply test _ ((strength c/200)*(δ/2)) R (by positivity)
  intro g hx hy hz hv hr he
  obtain ⟨hu,hm⟩ := orient e g hx hy hz
  rw [← Shell.orient_sum e g] at hv hr he ⊢
  rw [← hm] at hv
  exact floor _ hn hδ hv (b _ hu hr he)

#print axioms orient
#print axioms floor
#print axioms obstruct

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
