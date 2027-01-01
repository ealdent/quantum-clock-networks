import TorusGravitonSequenceDifference

/-! # Record and disturbance bounds in any outgoing frame -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}

variable {K : ℝ → End} {U : ℝ → ℝ → Motion}

open Sample (ev)

def pullTest (V : Motion) (B : End) : End :=
  V.symm.toLinearIsometry.toContinuousLinearMap.comp
    (B.comp V.toLinearIsometry.toContinuousLinearMap)

theorem pullTest_norm (V : Motion) (hc : ‖M‖ ≤ 1) : ‖pullTest V M‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖V.symm (M (V x))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine (M.le_of_opNorm_le hc (V x)).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map]


theorem ev_pullTest (V : Motion) (x : Hilbert) (B : End) :
    ev x (pullTest V B) = ev (V x) B := by
  rw [Sample.ev_eq,Sample.ev_eq,← V.inner_map_map]
  change (⟪V x,V (V.symm (B (V x)))⟫_ℂ).re = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- Bounds in any final frame. The observed estimate permits the final test
to depend on the complete record. The conditional bound is for postselection. -/
structure Gentle (P : Instrument ι) (x : Hilbert) (δ : ℝ) : Prop where
  normalized : ∑ i, P.prob x i = 1
  variation : ∑ i, |P.prob x i - P.ideal i| ≤ δ
  observed : ∀ (V : Motion) (B : ι → End), (∀ i, ‖B i‖ ≤ 1) →
    ∑ i, |ev (V (P.op i x)) (B i) - P.ideal i * ev (V x) (B i)| ≤ δ
  disturbance : ∀ (V : Motion) (B : End), ‖B‖ ≤ 1 →
    |∑ i, ev (V (P.op i x)) B - ev (V x) B| ≤ δ
  conditional : ∀ (V : Motion) (B : End), ‖B‖ ≤ 1 → ∀ S : Finset ι,
    0 < ∑ i ∈ S, P.prob x i →
    |(∑ i ∈ S, ev (V (P.op i x)) B)/(∑ i ∈ S, P.prob x i) - ev (V x) B| ≤
      2*δ/(∑ i ∈ S, P.prob x i)

variable {P : Instrument ι}

theorem Instrument.Close.gentle (hp : P.Close x a) (ha : 0 ≤ a) (hx : ‖x‖ = 1)
    (hd : 2*a ≤ δ) : Gentle P x δ where
  normalized := P.prob_sum hx
  variation := (hp.variation ha hx).trans hd
  observed V B hb := by
    simp_rw [← ev_pullTest]
    exact (hp.observed ha hx _ (fun i => pullTest_norm V (hb i))).trans hd
  disturbance V B hb := by
    simp_rw [← ev_pullTest]
    exact (hp.nonselective ha hx (pullTest_norm V hb)).trans hd
  conditional V B hb S hS := by
    simp_rw [← ev_pullTest]
    exact (hp.conditional ha hx (pullTest_norm V hb) S hS).trans
      (div_le_div_of_nonneg_right (by linarith) hS.le)

theorem Gentle.final {U₀ : ℝ → Motion} {B : End} (p : Gentle (pair M U₀ n s t) x δ)
    (hc : ‖B‖ ≤ 1) :
    |∑ b : Word n × Word n, ev (outgoing M U₀ s t x b) B - ev (U₀ t x) B| ≤ δ := by
  simpa only [pair_apply] using p.disturbance (U₀ t) B hc

theorem Gentle.post (p : Gentle P x δ) (V : Motion) (hc : ‖M‖ ≤ 1) (i : ι)
    (hi : 0 < P.prob x i) :
    |ev (V (P.post x i)) M - ev (V x) M| ≤ 2*δ/(P.prob x i) := by
  classical
  have h₁ := p.conditional V M hc {i} (by simpa only [Finset.sum_singleton])
  simp only [Finset.sum_singleton,← ev_pullTest] at h₁
  rw [← ev_pullTest,← ev_pullTest,Instrument.post_ev]
  exact h₁

#print axioms Instrument.Close.gentle
#print axioms Gentle.final
#print axioms Gentle.post

end ADM.Quantum.Osgood.Pair.Sequence
