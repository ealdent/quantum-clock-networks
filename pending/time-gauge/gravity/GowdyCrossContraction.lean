import GowdyCrossEnvelope

/-! # A uniform half contraction independent of the strip width -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real
variable {u v w : Bundle} {l r s B D K : ℝ}
open MeasureTheory
open scoped Interval
variable {f : Profile} {t : ℝ}

def Near (l r s K D : ℝ) (u v : Bundle) : Prop :=
  ∀ i t x, t ∈ Icc l r → |u i (t,x) - v i (t,x)| ≤ D * envelope K s t

def OnValues (l r K : ℝ) (P : Bundle → Prop) (F : Bundle → Bundle) :=
  ∀ u v, P u → P v → ∀ i t x A, t ∈ Icc l r →
    (∀ j, |u j (t,x)-v j (t,x)| ≤ A) → |F u i (t,x)-F v i (t,x)| ≤ K*A

def update (l r s : ℝ) (f : Profile) (F : Bundle → Bundle) (u : Bundle) :=
  solveLine l r s f (F u)

theorem contraction {P : Bundle → Prop} {F : Bundle → Bundle} (hs : s ∈ Icc l r)
    (hF : ∀ y, P y → OnStrip (F y) l r) (h : OnValues l r K P F)
    (hu : P u) (hv : P v) (hd : 0 ≤ D) (hn : Near l r s K D u v) (f : Profile) :
    Near l r s K (D/2) (update l r s f F u) (update l r s f F v) := by
  intro i t x ht
  have h1 := (sample_cont (hF u hu) (hs.1.trans hs.2) i (t,x)).intervalIntegrable (μ := volume) s t
  have h2 := (sample_cont (hF v hv) (hs.1.trans hs.2) i (t,x)).intervalIntegrable (μ := volume) s t
  simp only [update, solveLine,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub h1 h2]
  refine envelope_int hd ?_
  intro b hb
  have hbt := uIcc_subset_Icc hs ht hb
  unfold sample
  rw [cut_eq hbt]
  exact h u v hu hv i b _ _ hbt (fun j => hn j b _ hbt)

theorem line_bound (hs : s ∈ Icc l r) (hf : ∀ i x, |f i x| ≤ B)
    (hu : BoundedBy u l r D) (hd : 0 ≤ D) (hδ : D*(r-l) ≤ 1) :
    BoundedBy (solveLine l r s f u) l r (B+1) := by
  intro i t x ht
  refine (abs_add_le _ _).trans (add_le_add (hf i _) ?_)
  rw [←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D) ?_).trans ?_
  · intro b _
    rw [Real.norm_eq_abs]
    exact hu i (cut l r b) _ (cut_mem (hs.1.trans hs.2) _)
  · refine (mul_le_mul_of_nonneg_left ?_ hd).trans hδ
    exact abs_sub_le_iff.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩

#print axioms contraction
#print axioms line_bound

end ADM.Gowdy.Cross.Char
