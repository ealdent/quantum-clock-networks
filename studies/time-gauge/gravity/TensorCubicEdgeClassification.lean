import TensorCubicEdgeSplice

/-! # The divergent part of the vacuum correction classifies time and two derivatives -/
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

variable {p : ℝ → ℂ} (e : Catalog) (u : ℝ)

def Equivalent (f : ℝ → ℂ) (s : ℝ) (p : ℝ → ℂ) (t : ℝ) :=
  (jet f s = 0 ∧ jet p t = 0) ∨ (s = t ∧ jet f s = jet p t)

theorem coincide (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hc : c ≠ 0)
    (h : Equivalent f s p t) :
    offset e c u f s = offset e c u p t := by
  rcases h with ⟨a,b⟩|⟨rfl,h⟩
  · rw [vanishes e u hf hc a,vanishes e u hp hc b]
  · exact same e u hf hp hc h

theorem escape (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hc : c ≠ 0)
    (h : ¬ Equivalent f s p t) :
    Tendsto (fun K => ‖offset e c u p t K - offset e c u f s K‖) atTop atTop := by
  by_cases he : s = t
  · subst s
    have hk : jet (p-f) t ≠ 0 := by
      rw [jet_sub hp hf]
      exact fun a => h (Or.inr ⟨rfl,(sub_eq_zero.mp a).symm⟩)
    have hz : jet (0 : ℝ → ℂ) (t+1) = 0 := by simp [jet]
    have ht := mismatch e u (f:=0) (p:=p-f) contDiff_const (hp.sub hf) hc
      (show t+1 ≠ t by linarith) (fun a => hk a.2)
    rw [vanishes (f:=0) e u contDiff_const hc hz,diff (f:=p) (p:=f) e u hp hf hc] at ht
    simpa only [Pi.zero_apply,sub_zero,Pi.sub_apply] using ht
  exact mismatch e u hf hp hc he (fun a => h (Or.inl a))

theorem bounded_iff (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hc : c ≠ 0) :
    (∃ C : ℝ, ∀ᶠ K in (atTop : Filter (Finset Site)),
        ‖offset e c u p t K - offset e c u f s K‖ ≤ C) ↔ Equivalent f s p t := by
  constructor
  · rintro ⟨C,hC⟩
    by_contra hn
    obtain ⟨_,a,b⟩ := (hC.and ((escape e u hf hp hc hn).eventually
      (eventually_gt_atTop C))).exists
    exact b.not_ge a
  · intro h
    rw [coincide e u hf hp hc h]
    exact ⟨0,Eventually.of_forall fun K => by simp⟩

#print axioms coincide
#print axioms escape
#print axioms bounded_iff

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
