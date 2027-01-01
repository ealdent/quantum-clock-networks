import SliceProperUpper
import SliceProperLower

/-! # Finite proper-time readings with two-sided energy costs -/
noncomputable section
namespace ADM.Slice.Proper
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (proper)
open Quantum.TorusAtlas.Homogeneous.Einstein (clockValue durations)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

variable {s c a p T ε t r : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

open Resolve Pair GroupLaw Mesh
variable {d e α : ℝ} (q : Launch u a j p T ε γ) (b : Gauge u)
include q

/-- Equivalently, require success at every physical reading in the closed
proper-time interval. The orbit is evaluated at the inverse calibration. -/
theorem records_iff {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : ℝ → Op E) (D : Detector ι E) (v : E) :
    Records b γ U D v T d e ↔
      ∀ y ∈ Icc (τ b γ (-(T/4))) (τ b γ (T/4)),
        1-e ≤ D.success d y (U (decode b γ T y) v) := by
  have hl : -T ≤ -(T/4) := by linarith [q.duration]
  have hh : T/4 ≤ T := by linarith [q.duration]
  have hm : -(T/4) ≤ T/4 := by linarith [q.duration]
  have hsub : Icc (-(T/4)) (T/4) ⊆ Icc (-T) T := Icc_subset_Icc hl hh
  constructor
  · intro h y hy
    obtain ⟨t,ht,rfl⟩ := onto q b hl hh hm hy
    rw [decode_exact q b (abs_le.mpr (hsub ht))]
    exact h t (abs_le.mpr ht)
  intro h t ht
  have hs := (strict q b).monotoneOn
  have hv := hsub (abs_le.mp ht)
  have h' := h (τ b γ t) ⟨hs (hsub (left_mem_Icc.mpr hm)) hv (abs_le.mp ht).1,
    hs hv (hsub (right_mem_Icc.mpr hm)) (abs_le.mp ht).2⟩
  rwa [decode_exact q b (abs_le.mpr hv)] at h'

/-- A single instrument that meets the prescribed uniform accuracy, with
explicit lower and upper costs on the same strong-domain state. -/
theorem clock (hd : 0 < d) (hT : 144*d ≤ slow c*T)
    (hp : 0 < α) (he : 0 < e) (he' : e < 1) :
    ∃ (g : Grid T ((d/fast c)/2)) (x : ↥(GroupLaw.domain Hardy.flow)),
      ‖x.val‖ = 1 ∧
      (∀ b : Gauge u, Records b γ Hardy.flow (meter q g) x.val T d e) ∧
      (⟪x.val,energy Hardy.flow x⟫_ℂ).re ∈
        Icc (slow c*Real.log (1/(4*e))/(56*d)) (α + 2*fast c*Real.log (4/e)/d) ∧
      ‖energy Hardy.flow x‖ ≤ α + 4*fast c*Real.log (4/e)/d ∧
      τ b γ (T/4) - τ b γ (-(T/4)) ≤ (g.n:ℝ)*(2*d) ∧
      g.n = ⌊4*fast c*T/d⌋₊ + 1 := by
  have hh : d ≤ fast c*(T/2) := by
    linarith only [hd,hT,mul_le_mul_of_nonneg_right (rates u.branch).2 q.duration.le]
  obtain ⟨g,x,hn,hx,hm,hb,_,hr⟩ := prepare q hd hh hp he he'.le
  have hc := (record_count q b (hr b) hd.le he').2
  rw [Fintype.card_fin] at hc
  exact ⟨g,x,hx,hr,⟨hardy_lower q b hx hd he.le hT (hr b),hm.le⟩,hb,hc,hn⟩

#print axioms records_iff
#print axioms clock
end ADM.Slice.Proper
