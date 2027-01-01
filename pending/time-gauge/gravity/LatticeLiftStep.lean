import LatticeLiftStage

/-! # The nonlinear step for simultaneous scalar and momentum constraints -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
open LatticeCharge (Site Data charge)

theorem energy_step {h : Tensor R} {c : ℝ} {n : ℕ} {P : ℝ → Tensor R} {L : Tensor R}
    (hh : Transverse h) (hc : c ≠ 0) (hp : Stage h c n P L)
    {F : ℝ → R} (hf : Taylor h F)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), residual h c t (P t) = t^(n+2) • F t)
    {A : Tensor R} (ha : Fourier A) (ht : pair delta A = (2/c:ℝ) • F 0) :
    ∃ G, Taylor h G ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      residual h c t (P t + t^(n+2) • A) = t^(n+1+2) • G t := by
  have hr := hf.add (change_reg hh c hp.reg ha (n+2))
  have hz : F 0 + change h c 0 (P 0) A ((0:ℝ)^(n+2)) = 0 := by
    rw [hp.start,zero_pow (by omega : n+2 ≠ 0),change_zero,ht,smul_smul,
      show (c/2)*(2/c)=1 by field_simp,one_smul,add_neg_cancel]
  obtain ⟨G,hg,hg'⟩ := hr.peel hh hz
  refine ⟨G,hg,?_⟩
  filter_upwards [he,hg'] with t hE hG
  rw [residual_change,hE,← smul_add,hG,smul_smul,← pow_succ]

theorem Stage.extend {S : Finset Site} {x : Data} {c : ℝ} {n : ℕ}
    {P : ℝ → Tensor R} {L : Tensor R} (hp : Stage (metricField S x) c n P L)
    (hc : c ≠ 0) :
    ∃ A, Correction A ∧ Stage (metricField S x) c (n+1) (fun t => P t + t^(n+2) • A) A := by
  have hh := metric_tt S x
  obtain ⟨F,hf,he⟩ := hp.energy
  obtain ⟨A,ha,hτ,hd⟩ := correction_exists hh.trig hp.poly hp.mean (hf.trig.scale (2/c))
  refine ⟨A,ha,fun t => sym_plus (hp.sym t) (sym_scale ha.sym _),
    hp.reg.add ((MatrixTaylor.fixed ha.trig).param_mul _),?_,ha.trig,ha.no_mean S x,
    energy_step hh hc hp hf he ha.trig hτ,momentum_step hh hp hd⟩
  rw [hp.start,zero_pow (by omega : n+2 ≠ 0),zero_smul,add_zero]

#print axioms Stage.extend
end ADM.Quantum.LatticeLift
