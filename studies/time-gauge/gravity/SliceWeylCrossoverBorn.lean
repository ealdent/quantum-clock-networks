import SliceWeylCrossoverBase

/-! # The detector probability at an arbitrary finite time -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Crossover
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open Branch.Coherent (select select_apply select_projection)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

def reading (R : ℕ) (t : ℝ) : ℂ :=
  ⟪flow t (state R),detector R (flow t (state R))⟫_ℂ

private theorem arm_weight : conj ((1 + Complex.I)/2) * ((1 + Complex.I)/2) = 1/2 := by
  rw [map_div₀,map_add,map_one,Complex.conj_I,map_ofNat]
  linear_combination (-1/4:ℂ) * Complex.I_mul_I

theorem amplitude (R : ℕ) (t : ℝ) :
    ⟪state R,flow t (state R)⟫_ℂ =
    (phase (-(total (Reserve.encode R 0)*t)) +
      phase (-(total (Reserve.encode R first)*t))) / 2 := by
  rw [state,map_smul,map_add,base_flow,signal_flow,inner_smul_left,inner_smul_right,
    ← mul_assoc,arm_weight]
  simp only [base,signal,inner_add_right,inner_smul_right,inner_add_left,Line.atom_inner,
    if_neg (distinct R),if_neg (distinct R).symm,ite_true,add_zero,zero_add]
  ring

private theorem phase_pair (a b : ℝ) :
    ((phase a + phase b)/2) * conj ((phase a + phase b)/2) =
      ((1:ℂ) + (Real.cos (a-b):ℂ))/2 := by
  have hn (u : ℝ) : phase u * conj (phase u) = 1 := by
    rw [← phase_neg,← phase_add,add_neg_cancel,Particles.phase_zero]
  have hp : phase a * conj (phase b) = phase (a-b) := by
    rw [← phase_neg,← phase_add,sub_eq_add_neg]
  have hm : phase b * conj (phase a) = conj (phase (a-b)) := by
    rw [← hp,map_mul,starRingEnd_self_apply,mul_comm]
  have hc : phase (a-b) + conj (phase (a-b)) = 2*(Real.cos (a-b):ℂ) := by
    rw [Complex.add_conj,phase,Complex.exp_ofReal_mul_I_re]
    push_cast
    rfl
  rw [map_div₀,map_add,map_ofNat]
  linear_combination (1/4:ℂ) * (hn a) + (1/4:ℂ) * (hn b) +
    (1/4:ℂ) * hp + (1/4:ℂ) * hm + (1/4:ℂ) * hc

theorem probability {R : ℕ} (hR : 1 < R) (t : ℝ) :
    reading R t = ((1:ℂ) + (Real.cos ((1+δ R)*t):ℂ))/2 := by
  rw [reading,detector,select_apply,inner_smul_right,← inner_conj_symm (flow t (state R))
    (state R),amplitude,phase_pair]
  rw [show -(total (Reserve.encode R 0)*t) - -(total (Reserve.encode R first)*t) =
      (1+δ R)*t by rw [← gap hR]; ring]

theorem probability_real {R : ℕ} (hR : 1 < R) (t : ℝ) :
    (reading R t).re = (1 + Real.cos ((1+δ R)*t))/2 := by
  rw [probability hR,← Complex.ofReal_one,← Complex.ofReal_add,
    ← Complex.ofReal_ofNat,← Complex.ofReal_div,Complex.ofReal_re]

theorem probe_expansion {R : ℕ} (hR : 1 < R) (t : ℝ) :
    phase t * reading R t =
      phase t / 2 + phase ((2+δ R)*t) / 4 + phase (-(δ R)*t) / 4 := by
  have hc (s : ℝ) : phase s + phase (-s) = 2*(Real.cos s:ℂ) := by
    rw [phase_neg,Complex.add_conj,phase,Complex.exp_ofReal_mul_I_re]
    push_cast
    rfl
  rw [probability hR,show (2+δ R)*t = t+(1+δ R)*t by ring,
    show -(δ R)*t = t + -((1+δ R)*t) by ring,
    phase_add t ((1+δ R)*t),phase_add t (-((1+δ R)*t))]
  linear_combination -(phase t / 4) * (hc ((1+δ R)*t))

#print axioms amplitude
#print axioms probability
#print axioms probability_real
#print axioms probe_expansion
end ADM.Slice.Tidal.Fock.Crossover
