import GowdyCrossADMReconstruct

/-! # Canonical completion to a vacuum metric with both polarizations

For given positive scale, orientation and a pair of periodic C² fields,
the field Hamilton equations and one vanishing translation charge are
necessary and sufficient for a periodic vacuum completion. The global
momentum conjugate to log length fixes its one integration constant.

Uniqueness is on the entire positive time domain. The input is a pair
of field histories. Existence of the nonlinear histories from initial
data is a separate question.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Cauchy Real Set
open ArealReduction (piAt)
set_option maxHeartbeats 1250000
set_option maxRecDepth 3000

variable {L R ε : ℝ} {φ ψ γ δ : Field} {d j : Data}

theorem Completion.pi_difference (h : Completion L φ ψ γ) (h' : Completion L φ ψ δ)
    (hL : 0 < L) (hR : 0 < R) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (ε : ℝ) :
    piAt ε L φ γ R - piAt ε L φ δ R = 2*π*ε*L * (γ (R/L,0) - δ (R/L,0)) := by
  have ht := div_pos hR hL
  have hc := logMomentum_cont ε L (R/L) ht hφ.regular h.smooth.regular
  have hc' := logMomentum_cont ε L (R/L) ht hφ.regular h'.smooth.regular
  rw [piAt_eq,piAt_eq,← intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _)]
  trans ∫ _ in 0..2*π, ε * L * (γ (R/L,0) - δ (R/L,0))
  · refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← h.difference h' hL hφ hψ ht (R/L,x) ht]
    unfold logMomentum
    ring
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

theorem Completion.unique_pi (h : Completion L φ ψ γ) (h' : Completion L φ ψ δ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (he : piAt ε L φ γ R = piAt ε L φ δ R) : EqOn γ δ halfPlane := by
  have hn : ε ≠ 0 := fun e => by simp [e] at hε
  have hm := h.pi_difference h' hL hR hφ hψ ε
  rw [he,sub_self,eq_comm] at hm
  exact h.unique h' hL hφ hψ (div_pos hR hL)
    (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left
      (mul_ne_zero (mul_ne_zero (by positivity) hn) hL.ne')))

/-- Fix the integration constant by specifying the log-length momentum at R. -/
def recover (ε L R : ℝ) (φ ψ : Field) (m : ℝ) :=
  primitive φ ψ ((m - piAt ε L φ (primitive φ ψ 0 (R/L)) R) / (2*π*ε*L)) (R/L)

theorem Slice.recover (h : Slice ε L R φ ψ d j)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hf : Periodic φ) (hh : Periodic ψ)
    (hw : PairEvolution ε L φ ψ) (hz : translation d j = 0) (m : ℝ) :
    Completion L φ ψ (Canonical.recover ε L R φ ψ m) ∧
    AreaEvolution ε L φ ψ (Canonical.recover ε L R φ ψ m) ∧
    piAt ε L φ (Canonical.recover ε L R φ ψ m) R = m := by
  have h₁ := (pair_iff hε hL hφ hψ).mp hw
  have h₂ := (h.zero_iff hε hL hR hφ hψ hf).mp hz
  have hc := h₁.completion hL hφ hψ hf hh (div_pos hR hL) h₂
  have hg : Completion L φ ψ (Canonical.recover ε L R φ ψ m) := hc _
  refine ⟨hg,hg.area hε hL hφ hψ hf,?_⟩
  have hn : ε ≠ 0 := fun e => by simp [e] at hε
  have hn' : 2*π*ε*L ≠ 0 := mul_ne_zero (mul_ne_zero (by positivity) hn) hL.ne'
  have hd := hg.pi_difference (hc 0) hL hR hφ hψ ε
  unfold Canonical.recover at hd ⊢
  rw [primitive_base,primitive_base,sub_zero,mul_div_cancel₀ _ hn'] at hd
  exact sub_left_inj.mp hd

theorem Slice.completion_iff (h : Slice ε L R φ ψ d j)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hf : Periodic φ) (hh : Periodic ψ) (m : ℝ) :
    PairEvolution ε L φ ψ ∧ d.momentum + j.momentum = 0 ↔
    ∃ γ, Completion L φ ψ γ ∧ piAt ε L φ γ R = m ∧
      ∀ δ, Completion L φ ψ δ → piAt ε L φ δ R = m → EqOn γ δ halfPlane := by
  rw [← translation_eq]
  constructor
  · rintro ⟨hw,hz⟩
    obtain ⟨hg,_,hp⟩ := h.recover hε hL hR hφ hψ hf hh hw hz m
    exact ⟨_,hg,hp,fun _ hv hv' => hg.unique_pi hv hε hL hR hφ hψ (hp.trans hv'.symm)⟩
  · rintro ⟨γ,hg,_,_⟩
    exact (h.reconstruction hε hL hR hφ hψ hf hh (γ (R/L,0))).mpr ⟨γ,hg,rfl⟩

#print axioms Completion.pi_difference
#print axioms Completion.unique_pi
#print axioms recover
#print axioms Slice.recover
#print axioms Slice.completion_iff
end ADM.Gowdy.Cross.Canonical
