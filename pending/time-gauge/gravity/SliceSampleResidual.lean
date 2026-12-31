import SliceBinaryCellPacket
import SliceSamplePartition

/-! # A single geometric test detects the defect of every nonzero state -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Sample
open Pair Shift Hardy Binary MeasureTheory
variable (D : Direct.Bundle) (R : Bool → ℝ) (h : ℝ)
  {tag : ℝ → Bool} (hm : Measurable tag) {z : Jet}
/-- Read the off-shell commutator error at the test surface itself. -/
def residual (z : Jet) (i : Fin 3) (m : V →L[ℝ] ℝ) (ψ : Space) : Space :=
  (Sample.anomaly R h (regular_one site) (regular_zero site) (regular_pulse site (i,false))
    (regular_zero site) tag hm D
    (probe D.patch (inclined z) (x:=0) (by simp [site]) m ψ)).val (inclined z)

theorem single_factor (hz : z ∈ D.patch.dom) (i : Fin 3) (m : V →L[ℝ] ℝ) (ψ : Space) :
    let Q := unsharp tag hm false
    residual D R h hm z i m ψ =
      -((h:ℂ)^2 • ((m (z.2 (response (D.chart (R false)) (D.chart (R true))
        z (coord i))) : ℂ) • (Q-Q*Q) ψ)) := by
  dsimp only
  unfold residual Sample.anomaly
  rw [unsharp_binary hm]
  exact (anomaly_probe D R h (unsharp tag hm false) (inclined_good hz) (x:=0)
    (S:=site) (by simp [site]) (regular_pulse site (i,false)) m ψ).trans
      (by simp only [pulse_slope,inclined_origin,weights])

theorem test_factor (hh : h ≠ 0) (hz : z ∈ D.patch.dom)
    (hd : (D.chart (R false)).g z.1 ≠ (D.chart (R true)).g z.1) :
    ∃ᶠ L in 𝓝 z.2, (z.1,L) ∈ D.patch.dom ∧
      ∃ (i : Fin 3) (m : V →L[ℝ] ℝ) (c : ℂ), c ≠ 0 ∧
        ∀ (f : ℝ → Bool) (hf : Measurable f) (ψ : Space),
          let Q := unsharp f hf false
          residual D R h hf (z.1,L) i m ψ = c • (Q-Q*Q) ψ := by
  intro hbad
  apply hd
  apply metric_of_response (f:=D.chart (R false)) (g:=D.chart (R true)) (z:=z) hz hz
  have hj : ∀ᶠ L in 𝓝 z.2, (z.1,L) ∈ D.patch.dom :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually (D.patch.isOpen.eventually_mem hz)
  filter_upwards [hbad,hj] with L hn hl
  apply response_coord
  intro i
  by_contra hi
  let u := response (D.chart (R false)) (D.chart (R true)) (z.1,L) (coord i)
  let m := D.patch.g z.1 (L u)
  have hp : 0 < m (L u) := D.patch.pos _ hl u hi
  apply hn
  refine ⟨hl,i,m,-((h:ℂ)^2 * (m (L u) : ℂ)),neg_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))
    (Complex.ofReal_ne_zero.mpr hp.ne')),?_⟩
  intro f hf ψ
  dsimp only
  rw [single_factor D R h hf hl,neg_smul,mul_smul]
#print axioms single_factor
#print axioms test_factor

end Sample

end ADM.Slice
