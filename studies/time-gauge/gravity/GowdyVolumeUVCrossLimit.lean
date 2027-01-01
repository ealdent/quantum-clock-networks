import GowdyVolumeUVInvert
import GowdyVolumeUVSample
import GowdyVolumeUVReadSeq
import GowdyVolumeUVTailSeq

/-! # Signed momentum from field tests on any accumulating set of slices -/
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


def crossTest (U : ℝ → ℝ → Op State) (a b : ℝ) (n : ℕ) :=
  (probe U a b n 2).trans (field n (-2))

def crossPair (a b : ℝ) (n : ℕ) (k : ℝ) :=
  (rotated k b a n (push 2)).trans (push (-2))

theorem cross_ae (hu : Propagates U) (a b : ℝ) (n : ℕ) (x : State) :
    ∀ᵐ k : ℝ, crossTest U a b n x k = site ground n (crossPair a b n k) (x k) := by
  filter_upwards [field_ae n (-2) (probe U a b n 2 x),probe_ae hu a b n 2 x] with k h g
  simp only [crossTest,crossPair,Product.site_trans,LinearIsometryEquiv.trans_apply,h,g]

variable {B : ℕ → ℝ} {m : ℕ → ℕ} {p : ℝ}

theorem cross_limit (hu : Propagates U) (hb : Tendsto B atTop (𝓝 a))
    (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => transit (B n) a (m n)) atTop (𝓝 (-p))) (x y : State) :
    Tendsto (fun n => ⟪x,crossTest U a (B n) (m n) y⟫_ℂ)
      atTop (𝓝 (∫ k : ℝ, (2-phase (p/k))⁻¹ * ⟪x k,y k⟫_ℂ)) := by
  refine VolumeUVDirect.tail_weak_seq ground m hm _ (fun n => crossPair a (B n) (m n))
    (fun n => cross_ae hu a (B n) (m n)) (fun k => (2-phase (p/k))⁻¹) ?_ x y
  intro k hk
  refine (seq_overlap hk hb hm ht).congr fun n => ?_
  rw [LinearIsometryEquiv.inner_map_eq_flip,push_symm]
  rfl

theorem Sees.seq (h : Sees U S a T) (hu : Propagates U)
    (hb : Tendsto B atTop (𝓝 a)) (hs : ∀ n, B n ∈ S) (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => transit (B n) a (m n)) atTop (𝓝 (-p))) : Responds T p := by
  intro x y
  refine tendsto_nhds_unique (cross_limit hu hb hm ht x (T y))
    ((cross_limit hu hb hm ht (ContinuousLinearMap.adjoint T x) y).congr fun n => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [crossTest,LinearIsometryEquiv.trans_apply,h.now,h.later _ (hs n)]

/-- Arbitrarily close readings suffice, even on one side with arbitrary spacing. -/
theorem Sees.locality (h : Sees U S a T) (hu : Propagates U) (hs : a ∈ closure (S \ {a}))
    (A : Set ℝ) (hA : MeasurableSet A) (x : State) :
    T (ArealWindow.event hA x) = ArealWindow.event hA (T x) := by
  obtain ⟨B,hb,hi,hd⟩ := sample_side hs
  refine responds_local ?_ A hA x
  intro p hp
  rcases hd with hr|hl
  · let d := fun n => 8*Real.pi*(Real.exp (B n) - Real.exp a)
    have he : Tendsto d atTop (𝓝 0) := by
      simpa only [d,sub_self,mul_zero] using (hb.rexp.sub_const (Real.exp a)).const_mul (8*Real.pi)
    have hd' (n) : 0 < d n := mul_pos (by positivity)
      (sub_pos.mpr (Real.exp_lt_exp.mpr (hr n)))
    obtain ⟨m,hm,ht⟩ := tune hp hd' he
    left
    refine h.seq hu hb hi hm (ht.neg.congr fun n => ?_)
    simp only [d,transit]
    ring
  · let d := fun n => 8*Real.pi*(Real.exp a - Real.exp (B n))
    have he : Tendsto d atTop (𝓝 0) := by
      simpa only [d,sub_self,mul_zero] using (hb.rexp.const_sub (Real.exp a)).const_mul (8*Real.pi)
    have hd' (n) : 0 < d n := mul_pos (by positivity)
      (sub_pos.mpr (Real.exp_lt_exp.mpr (hl n)))
    obtain ⟨m,hm,ht⟩ := tune hp hd' he
    right
    refine h.seq hu hb hi hm ?_
    rw [neg_neg]
    exact ht.congr fun n => by simp only [d,transit]; ring

#print axioms cross_ae
#print axioms cross_limit
#print axioms Sees.seq
#print axioms Sees.locality

end ADM.Gowdy.VolumeUV.Rigidity
