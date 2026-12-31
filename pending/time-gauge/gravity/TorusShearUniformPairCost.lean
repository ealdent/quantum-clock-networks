import TorusShearUniformPairTest

/-! # The quartic cost is necessary even if both ordered bits are retained -/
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
open Trials

def paired (A B : ℝ) (i : Bool × Bool) :=
  (binary A i.1 * binary A i.2 + binary B i.1 * binary B i.2)/2

theorem paired_total (A B : ℝ) : ∑ i, paired A B i = 1 := by
  simp only [Fintype.sum_prod_type,paired,Fintype.sum_bool,binary,if_true,
    Bool.false_eq_true,if_false]
  ring

theorem paired_agreement (A B : ℝ) :
    paired A B (true,true) + paired A B (false,false) = (agree A A + agree B B)/2 := by
  simp only [paired,agree,binary,if_true,Bool.false_eq_true,if_false]
  ring

theorem paired_lower {A B Q η e : ℝ} {N : ℕ}
    (hA : A ∈ Icc (0:ℝ) 1) (hB : B ∈ Icc (0:ℝ) 1) (hQ : |Q-1/2| ≤ 1/4)
    (hm : (A+B)/2 = Q) (hclose : |A-Q| ≤ η) (he : 0 < e) (hf : e ≤ 1/4)
    (D : Record (Bool × Bool) N → ℝ) (hD : ∀ i, D i ∈ Icc (0:ℝ) 1)
    (h₁ : 1-e ≤ ∑ i, Trials.weight (paired A B) i * D i)
    (h₂ : ∑ i, Trials.weight (paired Q Q) i * D i ≤ e) :
    Real.log (1/e) ≤ 128*(N:ℝ)*η^4 := by
  have hp (i) : 0 ≤ paired A B i := div_nonneg (add_nonneg
    (mul_nonneg (binary_pos hA _) (binary_pos hA _))
    (mul_nonneg (binary_pos hB _) (binary_pos hB _))) (by norm_num)
  have hq (i : Bool) : 1/4 ≤ binary Q i := by
    rw [abs_le] at hQ
    cases i <;> simp only [binary,if_true,Bool.false_eq_true,if_false] <;> linarith
  have hmin (i : Bool × Bool) : 1/16 ≤ paired Q Q i := by
    rw [paired,add_self_div_two]
    exact (show (1:ℝ)/16 = 1/4*(1/4) by norm_num).le.trans
      (mul_le_mul (hq _) (hq _) (by norm_num) (by linarith only [hq i.1]))
  have hc (i : Bool × Bool) : |paired A B i - paired Q Q i| ≤ η^2 := by
    have hr := pow_le_pow_left₀ (abs_nonneg _) hclose 2
    rw [sq_abs] at hr
    have hb : B = 2*Q-A := by linarith only [hm]
    rw [hb,abs_le]
    rcases i with ⟨x,y⟩
    cases x <;> cases y <;> simp only [paired,binary,if_true,Bool.false_eq_true,if_false] <;>
      constructor <;> linarith only [hr,sq_nonneg (A-Q)]
  have h := testing hp (paired_total _ _) (paired_total _ _)
    (by norm_num : (0:ℝ)<1/16) hmin hc hD he (by linarith only [hf]) h₁ h₂
  norm_num at h
  linarith only [h,confidence_factor he hf]

/-- At a least-speed kick, every randomized decoder of the full ordered
pairs needs order (v τ)⁻⁴ samples even against balanced dephasing alone. -/
theorem Calibrated.pair_necessary {D : ℝ → Synthesis.Device} {X : ℝ → ↥neutral} {τ : ℝ}
    (q : Calibrated u a j Γ b d T δ D X)
    (r : Band u a j b d T ε v Γ) (hτ : 0 < τ) (hT : τ ≤ T) (hδ : δ ≤ v*τ/64) :
    ∃ p, b ≤ |p| ∧ |p| ≤ d ∧
      let A := coherent (D τ) j (X p)
      let B := coherent (D τ) j (mirror j (X p))
      let Q := mixture (D τ) j (X p) (1/2)
      ∀ e : ℝ, 0 < e → e ≤ 1/4 →
      ∀ N : ℕ, ∀ dec : Record (Bool × Bool) N → ℝ, (∀ i, dec i ∈ Icc (0:ℝ) 1) →
      1-e ≤ ∑ i, Trials.weight (paired A B) i * dec i →
      (∑ i, Trials.weight (paired Q Q) i * dec i) ≤ e →
      Real.log (1/e) ≤ 128*(N:ℝ)*(v*τ)^4 := by
  obtain ⟨p,hl,hp,heq⟩ := r.attained
  refine ⟨p,hl,hp,?_⟩
  dsimp only
  intro e he hf N dec hdec hc hm
  let z := (1/2:ℝ)
  have hz : z ∈ Icc (0:ℝ) 1 := by unfold z;constructor <;> norm_num
  have ht := (abs_of_pos hτ).le.trans hT
  have h := r.ticks p hl hp τ 0 ht (by simpa using (r.rays p hp).duration.le)
  rw [r.toFan.dial_zero hp,sub_zero,sub_zero,abs_of_pos hτ,heq] at h
  obtain ⟨h₁,h₂⟩ := q.fringe hl hp ht
  have hz' := h₂ z hz
  have hd : v*τ ≤ 1 := h.1.trans (Real.abs_sin_le_one _)
  refine paired_lower (q.probabilities hl hp ht).1 (q.opposite hl hp ht)
    (hz'.le.trans (by linarith only [hd,hδ])) (parity_marginal _ _ _) ?_ he hf dec hdec hc hm
  let F := 1/2 - dial u a j Γ p τ/4
  have ha := abs_sub_le (coherent (D τ) j (X p)) F (1/2)
  have hb := abs_sub_le (coherent (D τ) j (X p)) (1/2) (mixture (D τ) j (X p) z)
  have hu : |F-1/2| = |dial u a j Γ p τ|/4 := by
    rw [show F-1/2 = -(dial u a j Γ p τ/4) by unfold F;ring,abs_neg,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<4)]
  rw [hu] at ha
  rw [abs_sub_comm (1/2:ℝ)] at hb
  change |coherent (D τ) j (X p) - F| < δ at h₁
  linarith only [ha,hb,h₁,hz',hδ,h.2,mul_pos r.speed hτ]

#print axioms paired_total
#print axioms paired_agreement
#print axioms paired_lower
#print axioms Calibrated.pair_necessary
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
