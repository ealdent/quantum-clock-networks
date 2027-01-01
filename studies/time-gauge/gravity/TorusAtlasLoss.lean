import TorusAtlasSlope

/-! # A same-space locally Lipschitz generator is impossible
The tests are taken at exact, charge-neutral vacuum data. Only control
against the background itself is assumed, and only the momentum component
at one retained mode per initial state is needed.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open LatticeTT (freqSq)
open LatticeAtlas (envelope_pos seriesCharge)

theorem high_mode (B : ℝ) : ∃ i : Site, B < freqSq i.1.val := by
  obtain ⟨n,hn⟩ := exists_nat_gt B
  let k : LatticeTT.Lattice := ![(n:ℤ)+1,0,0]
  have e : TensorForm.Forward k := Or.inl (show (0:ℤ) < (n:ℤ)+1 by omega)
  refine ⟨(⟨k,e⟩,0),?_⟩
  change B < freqSq k
  simp [freqSq,k,Fin.sum_univ_three]
  nlinarith [show (0:ℝ) ≤ n by positivity]

theorem weighted_size (s : ℝ) (i : Site) (b : Fin 2) (a : ℝ) :
    envelope (idx i b) * ‖((s,a • wave i b,0) : State) - (s,0,0)‖ ≤ ‖a‖ := by
  have hp := envelope_pos (idx i b)
  have e : ‖((s,a • wave i b,0) : State) - (s,0,0)‖ = ‖a‖ * ‖wave i b‖ := by
    simp [Prod.mk_sub_mk,Prod.norm_def,norm_smul]
    positivity
  rw [e,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_wave _ _) hp.le)
    (norm_nonneg a)).trans ?_
  rw [mul_inv_cancel₀ hp.ne',mul_one]

variable (u : Atlas s c)

theorem Atlas.at_rest {x : Coord} (h : Ball s u.t (s,x,0)) :
    LatticeExact.Vacuum c (u.z (s,x,0)) (u.W (s,x,0)) := by
  rw [u.vacuum_series h]
  funext j
  simp [seriesCharge,LatticeCharge.angular,coefficient]

/-- Some neutral data arbitrarily close to the background violate any proposed
same-weight bound on the momentum rate. -/
theorem Atlas.force_unbounded (C : ℝ) (hc : 0 ≤ C) {U : Set State}
    (hU : U ∈ 𝓝 ((s,0,0):State)) :
    ∃ (d : State) (i : Site), d ∈ U ∧ Ball s u.t d ∧
      LatticeExact.Vacuum c (u.z d) (u.W d) ∧
      C * (envelope (idx i 0) * ‖d - (s,0,0)‖) <
        ‖u.force d (wave i 0) - u.force (s,0,0) (wave i 0)‖ := by
  have he : 0 < |-(-4/c)| * Real.exp s / 2 := by
    exact div_pos (mul_pos (abs_pos.mpr (neg_ne_zero.mpr (div_ne_zero (by norm_num) u.branch)))
      (Real.exp_pos s)) (by norm_num)
  obtain ⟨i,hi⟩ := high_mode (C / (|-(-4/c)| * Real.exp s / 2))
  have hbig : C < ‖-(-4/c) * (Real.exp s * freqSq i.1.val / 2)‖ := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg
      (show 0 ≤ Real.exp s * freqSq i.1.val / 2 from
        div_nonneg (mul_nonneg (Real.exp_pos _).le (LatticeTT.freqSq_nonneg _)) (by norm_num))]
    exact ((div_lt_iff₀ he).mp hi).trans_eq (by ring)
  by_contra! hall
  refine hbig.not_ge ((u.force_slope i 0).le_of_lip' hc ?_)
  let γ : ℝ → State := fun a => (s,a • wave i 0,0)
  have e : Tendsto γ (𝓝 0) (𝓝 (s,0,0)) := by
    simpa only [γ,zero_smul] using (show Continuous γ by unfold γ; fun_prop).tendsto 0
  filter_upwards [e.eventually hU,e.eventually u.near] with a ha hb
  simp only [zero_smul,sub_zero]
  exact (hall (γ a) i ha hb (u.at_rest hb)).trans
    (mul_le_mul_of_nonneg_left (weighted_size _ _ _ _) hc)

#print axioms high_mode
#print axioms Atlas.force_unbounded
end ADM.Quantum.TorusAtlas
