import LatticeExactRates
import LatticeExactTaylor

/-! # A common ball for all sufficiently small periodic amplitudes -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 500000
open LatticeLift
open LatticeCharge (Site Data charge)

variable {h k : Tensor R} {F : ℝ → R} {c M H K W B δ p : ℝ}

theorem source_initial (c : ℝ) (hh : Control h H) (hk : Mcost (fun _ => k) K)
    (he : ∀ j, avg (flux h k j) = 0) (hf : Cost (fun s => F (amp δ s)) B) :
    Source (system h k c F δ 0) (|2/c| * B + 27*H*K + 1) := by
  have hv := hh.cost.nonneg
  have hu := hk.nonneg
  have hb := hf.nonneg
  constructor
  · have e : (system h k c F δ 0).1 = (-(2/c):ℝ) • (fun s => F (amp δ s)) :=
      funext fun s => scalar_initial h k c F _
    rw [e]
    refine (hf.scale _).mono ?_
    rw [abs_neg]
    nlinarith
  · intro j
    have e : (system h k c F δ 0).2 j = -((1/2:ℝ) • (fun _ : ℝ => flux h k j)) :=
      funext fun s => shift_initial h k _ _
    rw [e]
    refine ((hh.flux hk j).scale (1/2)).neg.mono ?_
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    nlinarith [mul_nonneg (abs_nonneg (2/c)) hb]
  · intro j s
    change avg (shiftEq h k (amp δ s) 0 j) = 0
    rw [shift_initial,map_neg,map_smul,he,smul_zero,neg_zero]

theorem source_step (F : ℝ → R) (hc : c ≠ 0) (hh : Control h H) (hk : Mcost (fun _ => k) K)
    (hw : Cost (fun s => inv h (amp δ s)) W) (hp : Cost (param δ) p)
    (he : ∀ s, (g (path h (amp δ s))).q = delta + amp δ s • h)
    (hsmall : p ≤ 1 ∧ scalarRate H K M W c p ≤ 1/800 ∧ shiftRate H p ≤ 1/800)
    {X Y : Mat} {a : ℝ} (hx : Safe h X (2*M)) (h₀ : 0 ≤ a) (ha : a ≤ 2*M)
    (hy : Safe h Y a) : Source (system h k c F δ (X+Y) - system h k c F δ X - linear Y) (a/800) := by
  constructor
  · refine (scalar_cost F hc hh hk hw hp hsmall.1 he hx.cost ha hy.cost).mono ?_
    nlinarith [mul_le_mul_of_nonneg_right hsmall.2.1 h₀]
  · intro j
    refine (shift_cost (k := k) F c X hh hp hy.cost j).mono ?_
    nlinarith [mul_le_mul_of_nonneg_right hsmall.2.2 h₀]
  · intro j s
    change avg (shiftEq h k (amp δ s) (X s+Y s) j - shiftEq h k (amp δ s) (X s) j -
      divT chart (Y s) j) = 0
    rw [shift_step,flux_scale_right,map_neg,map_smul,map_smul,(hy.gauge s).2,
      smul_zero,smul_zero,neg_zero]

theorem periodic_solution {S : Finset Site} {x y : Data} (hc : c ≠ 0) (hz : charge S x y = 0)
    (hf : Taylor (metricField S x) F) :
    ∃ M, 0 < M ∧ ∀ᶠ δ in 𝓝 (0:ℝ), ∃ Z, Safe (metricField S x) Z (2*M) ∧
      system (metricField S x) (metricField S y) c F δ Z = 0 := by
  have hh := metric_tt S x
  have hk := metric_tt S y
  obtain ⟨H,hH⟩ := control hh.trig
  obtain ⟨K,hK,kcost⟩ := Mcost.fixed hk.trig
  obtain ⟨B,hB,hF⟩ := taylor_cost hf hh
  obtain ⟨W,_,hW⟩ := taylor_cost Taylor.inverse hh
  let M := 400*(|2/c| * B + 27*H*K + 1)
  have hm : 0 < M := by
    have := hH.cost.nonneg
    unfold M
    positivity
  have he (j : I) : avg (flux (metricField S x) (metricField S y) j) = 0 := by
    rw [charge_mean,hz]
    rfl
  refine ⟨M,hm,?_⟩
  filter_upwards [hF,hW,amp_near (path_q hh.sym),
    param_limit.eventually (small_rates H K M W c)] with δ h₁ h₂ h₃ h₄
  apply nonlinear S x _ M hm
  · rw [show M / 400 = |2/c| * B + 27*H*K + 1 by unfold M; ring]
    exact source_initial c hH kcost he h₁
  · exact fun hx h₀ ha hy => source_step F hc hH kcost h₂ (param_cost δ) h₃ h₄ hx h₀ ha hy

#print axioms source_step
#print axioms periodic_solution
end ADM.Quantum.LatticeExact
