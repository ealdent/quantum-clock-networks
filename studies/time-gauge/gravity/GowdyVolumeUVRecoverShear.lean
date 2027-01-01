import GowdyVolumeUVCrossLimit
import GowdyVolumeUVFiniteDeriv
import GowdyVolumeUVGlue

/-! # Passing from two-slice field tests to the opposite shear in the whole direct integral -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}


private theorem rational (r : ℝ) :
    ∃ f : ℕ → ℚ, Tendsto (fun i => (f i:ℝ)) atTop (𝓝 r) := by
  obtain ⟨u,hu,hv⟩ := mem_closure_iff_seq_limit.mp ((Rat.denseRange_cast (𝕜 := ℝ)) r)
  choose f hf using hu
  exact ⟨f,hv.congr (fun i => (hf i).symm)⟩

private theorem approx_aux (w a b : ℝ) (n : ℕ) (h r : ℝ)
    (H R : ℕ → ℚ) (hH : Tendsto (fun j => (H j:ℝ)) atTop (𝓝 h))
    (hR : Tendsto (fun j => (R j:ℝ)) atTop (𝓝 r)) (x : Radiation) :
    Tendsto (fun j => site ground n (twoStep w a b (H j) (R j)) x)
      atTop (𝓝 (site ground n (twoStep w a b h r) x)) := by
  let v := fun q : ℝ × ℝ => twoStep w a b q.1 q.2
  have hc (y : Oscillator) : Continuous (fun q => v q y) := by
    simpa only [v,Function.comp_def] using (twoStep_joint w a b).comp
      (continuous_id.prodMk (continuous_const (y := y)))
  have ht := (VolumeUVProduct.site_joint ground n (V := v) hc).tendsto ((h,r),x)
  have hh := ht.comp ((hH.prodMk_nhds hR).prodMk_nhds (tendsto_const_nhds (x := x)))
  simpa only [Function.comp_def,v] using hh

set_option maxHeartbeats 3400000 in
theorem approximate (n : ℕ) (g : ℝ) (hk : k ≠ 0)
    {B : ℕ → ℝ} (hb : Tendsto B atTop (𝓝[≠] a)) :
    ∃ u : ℕ → ℕ × ℚ × ℚ, ∀ x : Radiation,
      Tendsto (fun j => site ground n
        (twoStep (omega k n) a (B (u j).1) (u j).2.1 (u j).2.2) x)
        atTop (𝓝 (site ground n (opp g) x)) := by
  obtain ⟨i,hi⟩ := (hb.eventually (transverse (omega_ne hk n) a)).exists
  obtain ⟨h,r,hr⟩ := synthesize hi g
  obtain ⟨H,hH⟩ := rational h
  obtain ⟨R,hR⟩ := rational r
  refine ⟨fun j => (i,H j,R j),fun x => ?_⟩
  rw [← hr]
  exact approx_aux (omega k n) a (B i) n h r H R hH hR x

theorem Sees.opposite (h : Sees U S a T) (hu : Propagates U) (hs : a ∈ closure (S \ {a}))
    (n : ℕ) (g : ℝ) (x : State) :
    T (constLift (site ground n (opp g)) x) = constLift (site ground n (opp g)) (T x) := by
  obtain ⟨B,hB,ht⟩ := mem_closure_iff_seq_limit.mp hs
  have hb : Tendsto B atTop (𝓝[≠] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun i => (hB i).2⟩
  exact VolumeUVDirect.glue T (h.locality hu hs)
    (fun j : ℕ × ℚ × ℚ => sandwich U a (B j.1) n j.2.1 j.2.2)
    (fun j k => site ground n (twoStep (omega k n) a (B j.1) j.2.1 j.2.2))
    (fun j => sandwich_ae hu _ _ _ _ _)
    (fun j => h.sandwich_eq (hB j.1).1 n _ _)
    (site ground n (opp g)) (fun _ hk => approximate n g hk hb) x

#print axioms approximate
#print axioms Sees.opposite

end ADM.Gowdy.VolumeUV.Rigidity
