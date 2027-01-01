import GowdyVolumeUVFixedRead
import GowdyVolumeUVFixedLimit
import GowdyVolumeUVFixedAlign
import GowdyVolumeUVFixedGlue

/-! # Integer repetitions recover every reference shear -/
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

variable {G : ℝ → ℝ}

theorem Fixed.scaled (h : Fixed U S a G T) (hu : Propagates U)
    (hs : a ∈ closure (S \ {a})) (hG : ContinuousAt G a) (hg : G a ≠ 0)
    (n : ℕ) (t : ℝ) : Respects T (field n) (G a * t^2) := by
  obtain ⟨B,hB,hb⟩ := mem_closure_iff_seq_limit.mp hs
  have hb' : Tendsto B atTop (𝓝[≠] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb,Eventually.of_forall fun i => (hB i).2⟩
  refine VolumeUVDirect.glue T (h.locality hu hG hg hs)
    (fun j : ℕ × ℤ => sandwich U a (B j.1) n (j.2*G a) (G (B j.1)))
    (fun j k => site ground n (twoStep (omega k n) a (B j.1) (j.2*G a) (G (B j.1))))
    (fun j => sandwich_ae hu _ _ _ _ _)
    (fun j => respects_sandwich (h.reference n j.2) (h.later _ (hB j.1).1 n))
    (site ground n (push (G a*t^2))) ?_
  intro k hk
  obtain ⟨m,hc,hd⟩ := fixed_front (omega_ne hk n) hg a t hb'
  refine ⟨fun j => (j,m j),?_⟩
  exact site_limit n (twoStep_push (w := omega k n) (a := a)
    (B := B) (H := fun j => m j*G a) (t := t) hc hd (hG.tendsto.comp hb))

theorem Fixed.all_now (h : Fixed U S a G T) (hu : Propagates U)
    (hs : a ∈ closure (S \ {a})) (hG : ContinuousAt G a) (hg : G a ≠ 0)
    (n : ℕ) (r : ℝ) : Respects T (field n) r := by
  have hf (s : ℝ) (hp : 0 ≤ s / G a) : Respects T (field n) s := by
    have hf := h.scaled hu hs hG hg n (Real.sqrt (s / G a))
    rwa [Real.sq_sqrt hp,mul_div_cancel₀ _ hg] at hf
  rcases le_total 0 (r / G a) with hr|hr
  · exact hf _ hr
  have ht := (hf (-r) (by rw [neg_div]; exact neg_nonneg.mpr hr)).neg (field_add n)
  rwa [neg_neg] at ht

#print axioms Fixed.scaled
#print axioms Fixed.all_now

end ADM.Gowdy.VolumeUV.Rigidity
