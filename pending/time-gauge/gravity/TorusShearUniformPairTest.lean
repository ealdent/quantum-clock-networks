import TorusShearUniformPairs

/-! # Two repetitions per sign restore uniform detection -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
open Readout (pointer)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {s c a T ε p h t d δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {Γ : ℝ → ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {E : Fock.Lift.Scheme} {J : Reserve E} {R : ℕ} {w : Window u a}
  {K : Set Fock.Space} {M : ℕ → Marks}

namespace Counter
open Synthesis
open Regraph (Datum Mark Valid period)
variable {U : Datum} {b v : ℝ}
variable {D : ℝ → Synthesis.Device} {X : ℝ → ↥neutral} {τ e : ℝ}

private theorem agree_prob {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    agree x y ∈ Icc (0:ℝ) 1 := by
  have hu := sub_nonneg.mpr hx.2
  have hv := sub_nonneg.mpr hy.2
  exact ⟨add_nonneg (mul_nonneg hx.1 hy.1) (mul_nonneg hu hv),
    by unfold agree;linarith only [mul_nonneg hx.1 hv,mul_nonneg hy.1 hu]⟩

theorem Calibrated.opposite (q : Calibrated u a j Γ b d T δ D X)
    (hl : b ≤ |p|) (hp : |p| ≤ d) (ht : |t| ≤ T) :
    coherent (D t) j (mirror j (X p)) ∈ Icc (0:ℝ) 1 := by
  have h := (q.run p hl hp t ht).1
  have hm := mixer_unit (mirror_unit j) (mirror_sq j)
  have h₁ := score_bound h.gate (plain_sim (mirror_unit j)).unit (mixer (mirror j) (mirror j (X p)))
  rw [Causal.apply_norm hm _,h.second,one_pow] at h₁
  unfold coherent
  exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,(le_abs_self _).trans h₁⟩

/-- Use only the equality bit from each independent pair. The fair sign is
redrawn between pairs, held fixed within each pair. Classical arms may have
different fixed mixture weights in the two positions. -/
theorem Calibrated.pair_samples (q : Calibrated u a j Γ b d T δ D X) (w : Window u a)
    (r : Band u a j b d T ε v Γ) (hτ : 0 < τ) (hδ : δ ≤ v*τ/64)
    (he : 0 < e) (hl : b ≤ |p|) (hp : |p| ≤ d) (ht₀ : τ ≤ |t|) (ht : |t| ≤ T) :
    let A := coherent (D t) j (X p)
    let B := coherent (D t) j (mirror j (X p))
    let Q := mixture (D t) j (X p)
    let η := (v*τ)^2/8
    (A+B)/2 = Q (1/2) ∧
    ∀ z ∈ Icc (0:ℝ) 1, ∀ z' ∈ Icc (0:ℝ) 1,
      Reliable η e ((agree A A + agree B B)/2) (agree (Q z) (Q z')) (shots η e) := by
  have hv := mul_pos r.speed hτ
  have hη := show 0 < (v*τ)^2/8 by positivity
  have hu := mul_le_mul_of_nonneg_left ht₀ r.speed.le
  have hs := hu.trans (mul_le_mul_of_nonneg_right (r.lower p hl hp) (abs_nonneg _))
  have hr := q.recoil w r hl hp (hδ.trans (div_le_div_of_nonneg_right hu (by norm_num))) ht
  obtain ⟨hm,hpair⟩ := pair_contrast hr (hv.le.trans hs)
  obtain ⟨hA,hQ⟩ := q.probabilities hl hp ht
  have hB := q.opposite hl hp ht
  have hAA := agree_prob hA hA
  have hBB := agree_prob hB hB
  have hn := shots_bound hη e
  have hsq := pow_le_pow_left₀ q.accuracy.le hδ 2
  have hsq' := pow_le_pow_left₀ hv.le hs 2
  have hbase : 1/2 ≤ agree (mixture (D t) j (X p) (1/2)) (mixture (D t) j (X p) (1/2)) := by
    unfold agree
    linarith only [sq_nonneg (mixture (D t) j (X p) (1/2) - 1/2)]
  refine ⟨hm,?_⟩
  intro z hz z' hz'
  refine ⟨hη,⟨div_nonneg (add_nonneg hAA.1 hBB.1) (by norm_num),?_⟩,
    agree_prob (hQ _ hz) (hQ _ hz'),?_,?_⟩
  · linarith only [hAA.2,hBB.2]
  · intro x hx hb
    refine false_negative hx hη ?_ hb he (Nat.succ_pos _) hn
    apply le_trans _ (le_abs_self _)
    linarith only [hpair,hsq',hbase,sq_nonneg (v*τ)]
  · intro x hx hb
    refine false_positive hx hη ?_ hb he (Nat.succ_pos _) hn
    linarith only [q.classical_pair hl hp ht hz hz',hsq,sq_nonneg (v*τ)]

#print axioms Calibrated.opposite
#print axioms Calibrated.pair_samples
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
