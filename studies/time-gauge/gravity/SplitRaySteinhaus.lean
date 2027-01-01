import SplitRayTriangle
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Shrinking pulses rule out projective Cauchy tails at almost every time -/
noncomputable section
namespace ADM.Split.Oscillation
open SplitWick Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate Pointwise
open SplitWick.Recovery MeasureTheory Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {x y z : H}

variable {u : ℕ → ℝ → H} {δ : ℝ}

/-- For each tail and neighborhood there is a detectable displacement
of at least δ. Stationarity is for the transition probabilities only. -/
structure Fast (u : ℕ → ℝ → H) (δ : ℝ) : Prop where
  pos : 0 < δ
  unit : ∀ j t, ‖u j t‖ = 1
  cont : ∀ j, Continuous (u j)
  law : ∀ j t s, loss (u j s) (u j t) = loss (u j 0) (u j (t - s))
  jump : ∀ k : ℕ, ∀ U ∈ 𝓝 (0 : ℝ), ∃ j ≥ k, ∃ t ∈ U, δ ≤ loss (u j 0) (u j t)

def closeTail (u : ℕ → ℝ → H) (δ : ℝ) (k : ℕ) : Set ℝ :=
  ⋂ j ≥ k, {t | loss (u k t) (u j t) ≤ δ / 16}

theorem Fast.closed (h : Fast u δ) (k : ℕ) : IsClosed (closeTail u δ k) := by
  refine isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  exact continuous_const.sub (((h.cont k).inner (𝕜:=ℂ) (h.cont j)).norm.pow 2)

theorem Fast.null (h : Fast u δ) (k : ℕ) : volume (closeTail u δ k) = 0 := by
  by_contra hpos
  have hU := Measure.sub_mem_nhds_zero_of_addHaar_pos volume (closeTail u δ k)
    (h.closed k).measurableSet (pos_iff_ne_zero.mpr hpos)
  have hV : {s | loss (u k 0) (u k s) < δ / 16} ∈ 𝓝 (0 : ℝ) := by
    refine (((loss_continuous (u k 0)).comp (h.cont k)).continuousAt).eventually
      (gt_mem_nhds ?_)
    rw [Function.comp_apply, self (h.unit k 0)]
    exact div_pos h.pos (by norm_num)
  obtain ⟨j,hj,a,⟨hU',hV'⟩,ha⟩ := h.jump k _ (inter_mem hU hV)
  obtain ⟨t,ht,s,hs,rfl⟩ := Set.mem_sub.mp hU'
  have hh : loss (u k s) (u k t) < δ / 16 := by rw [h.law]; exact hV'
  have h₁ : loss (u k t) (u j t) ≤ δ / 16 := mem_iInter₂.mp ht j hj
  have h₂ : loss (u k s) (u j s) ≤ δ / 16 := mem_iInter₂.mp hs j hj
  rw [← h.law] at ha
  rw [symmetric] at h₂
  linarith only [h.pos, ha, hh, h₁, h₂,
    triangle (h.unit j s) (h.unit k s) (h.unit j t),
    triangle (h.unit k s) (h.unit k t) (h.unit j t)]

theorem Fast.separated (h : Fast u δ) :
    ∀ᵐ t : ℝ, ∀ k : ℕ, ∃ j ≥ k, δ / 16 < loss (u k t) (u j t) := by
  have he : ∀ᵐ t : ℝ, t ∉ ⋃ k, closeTail u δ k := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using measure_iUnion_null h.null
  filter_upwards [he] with t ht k
  by_contra! hz
  exact ht (mem_iUnion.mpr ⟨k,mem_iInter₂.mpr hz⟩)

#print axioms Fast.closed
#print axioms Fast.null
#print axioms Fast.separated

end ADM.Split.Oscillation
