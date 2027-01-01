import GowdyVolumeUVFixed
import GowdyVolumeUVFixedSeq
import GowdyVolumeUVFixedSignal

/-! # The signed momentum is still resolved with a single continuous nonzero calibration -/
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

def choiceTest (G : ℝ → ℝ) (U : ℝ → ℝ → Op State) (a b : ℝ) (n : ℕ) :=
  (probe U a b n (G b)).trans (field n (-(G a)))

def choicePair (G : ℝ → ℝ) (a b : ℝ) (n : ℕ) (k : ℝ) :=
  (rotated k b a n (push (G b))).trans (push (-(G a)))

theorem choice_ae (hu : Propagates U) (a b : ℝ) (n : ℕ) (x : State) :
    ∀ᵐ k : ℝ, choiceTest G U a b n x k = site ground n (choicePair G a b n k) (x k) := by
  filter_upwards [field_ae n (-(G a)) (probe U a b n (G b) x),probe_ae hu a b n (G b) x] with k h g
  simp only [choiceTest,choicePair,Product.site_trans,LinearIsometryEquiv.trans_apply,h,g]

variable {B : ℕ → ℝ} {m : ℕ → ℕ} {p : ℝ}

theorem choice_limit (hu : Propagates U) (hG : ContinuousAt G a)
    (hb : Tendsto B atTop (𝓝 a))
    (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => transit (B n) a (m n)) atTop (𝓝 (-p))) (x y : State) :
    Tendsto (fun n => ⟪x,choiceTest G U a (B n) (m n) y⟫_ℂ)
      atTop (𝓝 (∫ k : ℝ, (1 + ((G a:ℂ)/2)^2 * (1 - phase (p/k)))⁻¹ * ⟪x k,y k⟫_ℂ)) := by
  refine VolumeUVDirect.tail_weak_seq ground m hm _ (fun n => choicePair G a (B n) (m n))
    (fun n => choice_ae hu a (B n) (m n)) (fun k => (1 + ((G a:ℂ)/2)^2 * (1 - phase (p/k)))⁻¹) ?_ x y
  intro k hk
  refine (seq_overlap_gain hk hb hm ht (hG.tendsto.comp hb)).congr fun n => ?_
  rw [LinearIsometryEquiv.inner_map_eq_flip,push_symm]
  rfl

theorem Fixed.seq (h : Fixed U S a G T) (hu : Propagates U)
    (hG : ContinuousAt G a) (hb : Tendsto B atTop (𝓝 a)) (hs : ∀ n, B n ∈ S) (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => transit (B n) a (m n)) atTop (𝓝 (-p))) : Reads T p (G a) := by
  intro x y
  refine tendsto_nhds_unique (choice_limit hu hG hb hm ht x (T y))
    ((choice_limit hu hG hb hm ht (ContinuousLinearMap.adjoint T x) y).congr fun n => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [choiceTest,LinearIsometryEquiv.trans_apply]
  rw [Respects.neg (h.now (m n)) (field_add (m n)) _,h.later _ (hs n)]

theorem reads_local {g : ℝ} (hg : g ≠ 0) (h : ∀ p : ℝ, 0 < p → Reads T p g ∨ Reads T (-p) g)
    (S : Set ℝ) (hS : MeasurableSet S) (x : State) :
    T (ArealWindow.event hS x) = ArealWindow.event hS (T x) := by
  have hp (p : ℝ) (hpos : 0 < p) (x : State) : T (signal p x) = signal p (T x) := by
    rcases h p hpos with hh|hh
    · exact hh.signal_eq hg x
    · simpa only [neg_neg] using signal_comm_neg (hh.signal_eq hg) x
  have ha (p : ℝ) (x : State) : T (signal p x) = signal p (T x) := by
    rcases lt_trichotomy p 0 with hh|rfl|hh
    · simpa only [neg_neg] using signal_comm_neg (hp (-p) (neg_pos.mpr hh)) x
    · have hz (z : State) : signal 0 z = z := by
        apply Lp.ext
        filter_upwards [signal_ae 0 z] with k hk
        rw [hk,zero_div,phase_zero,one_smul]
      rw [hz,hz]
    · exact hp p hh x
  refine VolumeUVDirect.char_local T ?_ S hS x
  intro p y z
  rw [← signal_inner,← signal_inner,ContinuousLinearMap.adjoint_inner_left,ha]

/-- Arbitrarily close readings suffice, even on one side with arbitrary spacing. -/
theorem Fixed.locality (h : Fixed U S a G T) (hu : Propagates U) (hG : ContinuousAt G a) (hg : G a ≠ 0)
    (hs : a ∈ closure (S \ {a}))
    (A : Set ℝ) (hA : MeasurableSet A) (x : State) :
    T (ArealWindow.event hA x) = ArealWindow.event hA (T x) := by
  obtain ⟨B,hb,hi,hd⟩ := sample_side hs
  refine reads_local hg ?_ A hA x
  intro p hp
  rcases hd with hr|hl
  · let d := fun n => 8*Real.pi*(Real.exp (B n) - Real.exp a)
    have he : Tendsto d atTop (𝓝 0) := by
      simpa only [d,sub_self,mul_zero] using (hb.rexp.sub_const (Real.exp a)).const_mul (8*Real.pi)
    have hd' (n) : 0 < d n := mul_pos (by positivity)
      (sub_pos.mpr (Real.exp_lt_exp.mpr (hr n)))
    obtain ⟨m,hm,ht⟩ := tune hp hd' he
    left
    refine h.seq hu hG hb hi hm (ht.neg.congr fun n => ?_)
    simp only [d,transit]
    ring
  · let d := fun n => 8*Real.pi*(Real.exp a - Real.exp (B n))
    have he : Tendsto d atTop (𝓝 0) := by
      simpa only [d,sub_self,mul_zero] using (hb.rexp.const_sub (Real.exp a)).const_mul (8*Real.pi)
    have hd' (n) : 0 < d n := mul_pos (by positivity)
      (sub_pos.mpr (Real.exp_lt_exp.mpr (hl n)))
    obtain ⟨m,hm,ht⟩ := tune hp hd' he
    right
    refine h.seq hu hG hb hi hm ?_
    rw [neg_neg]
    exact ht.congr fun n => by simp only [d,transit]; ring

#print axioms choice_ae
#print axioms choice_limit
#print axioms Fixed.seq
#print axioms reads_local
#print axioms Fixed.locality

end ADM.Gowdy.VolumeUV.Rigidity
