import TorusMotionSource
import TorusMotionAbsorb
import TorusMotionDivergence
import TorusMotionTaylor

/-! # Coercivity near the family of moving homogeneous data -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}
open TorusAtlas.Local (JointAt)
open TorusAtlas (weaken)
open TorusLapse (Cap)
variable {ε : ℝ} {F : Input → R}

theorem Absorbed.mono {D E : ℝ} (h : Absorbed u d D) (ht : D ≤ E) : Absorbed u d E where
  pos := h.pos
  gradient := h.gradient.trans (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))
  weak F := (h.weak F).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (add_nonneg (M_nonneg _) (G_nonneg _))) (Real.sqrt_nonneg _))
  choose η hη := by
    obtain ⟨f,h₁,h₂,h₃⟩ := h.choose η hη
    exact ⟨f,h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right ht (add_nonneg (Real.sqrt_nonneg _) hη.le))⟩

/-- The comparison is made before fixing a translation charge. -/
theorem positive (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d in 𝓝 (center s), Absorbed u d K := by
  obtain ⟨C,hc,hC⟩ := source_bounds u
  let D := max C (exp (-s)+1)
  have h₁ : 1 ≤ D := le_max_of_le_right (le_add_of_nonneg_left (Real.exp_pos _).le)
  have ht : ∀ᶠ d in 𝓝 (center s), exp (-d.1) ≤ D := by
    have h : Continuous (fun d : Input => exp (-d.1)) := by fun_prop
    have ht' := (h.continuousAt (x:=center s)).eventually
      (p:=fun r => r < exp (-s)+1) (gt_mem_nhds (lt_add_one (exp (-s))))
    exact ht'.mono fun _ hh => le_max_of_le_right hh.le
  obtain ⟨K,hk,ε,he,h⟩ := absorb h₁
  refine ⟨K,hk,?_⟩
  have hq := q_small u (by norm_num : (0:ℝ) < 1/256000)
  filter_upwards [u.near,ht,hq,(low_tendsto s).eventually hq,source_mean u he,
    hC,coefficient_small u he,test_small u he,remainder_small u he,divergence_small u he]
    with d hd ht' hq' hl hm hs he' hb hr hv
  exact h ⟨hd,ht',hq',hl,hm,fun f hf => (hs.2 f hf).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (G_nonneg _)) (W_nonneg _)),he'.1,he'.2,hb,hr,hv⟩

#print axioms Absorbed.mono
#print axioms positive

end ADM.Quantum.Motion
