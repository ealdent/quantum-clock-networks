import TorusComplement

/-! # The branch hypothesis is physically essential even at the center

The two signs of the homogeneous mean curvature give the same metric and
all the same shear and wave readings. Their shifted momenta differ by a
constant pure trace. -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Complementary
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout readout_rapid total total_free synth_wave)
open TensorForm (K K_pos K_ge_one Ray Forward forward_ne shift)
open LatticeGauge (parts strain strain_entry)
open TorusLapse (flatGauge metricRate Cap)
open TorusMetric (drift bend)
variable {s c : ℝ} {d : State} {u : Atlas s c}

open LatticeExact (Vacuum strong_momentum)
open LatticeChart (delta_trace)

def isotropic (c b : ℝ) : ADM.State R :=
  initial (flat 0) c (b • (delta : Tensor R)) (sym_scale delta_sym b)

theorem iso_shifted (c b : ℝ) :
    shiftedP c (flat 0) (isotropic c b) = b • (delta : Tensor R) := shifted_initial _ _ _

theorem iso_slice (c b : ℝ) : Slice c (0 : State) (flat 0) (isotropic c b) := by
  have ht {A : Tensor R} (ha : Free A) :
      avg (pair A (b • (delta : Tensor R))) = 0 := by
    rw [pair_rate,pair_comm,ha.trace,smul_zero,map_zero]
  have e : metricPart 0 (flat 0) = 0 := by simp [metricPart,flat_q]
  have h₀ : Free (0 : Tensor R) := by simpa using frame_free 0
  refine ⟨by change Free (metricPart 0 _); rwa [e],?_,?_,?_⟩
  · intro j
    change avg (pair _ (metricPart 0 _)) = 0
    rw [e,pair_zero,map_zero]
  · intro i
    change avg (pair _ (metricPart 0 _)) = coefficient 0 i
    simp [e,pair_zero,coefficient]
  rw [iso_shifted]
  constructor
  · intro j
    rw [ht (A:=TorusModuli.basis j) (Free.of_trig (TorusModuli.uniform_probe (Pi.single j 1)).tt)]
    simp
  intro i
  rw [ht (atom_free i)]
  simp [coefficient]

theorem iso_energy (c b : ℝ) :
    (g (flat 0)).energy (isotropic c b) (minimal (3*c^2/16)) =
      (-(3/2)*b*(b+c)) • (1:R) := by
  have hw : (g (flat 0)).w = 1 := by simpa [HJ.origin_volume] using (g (flat 0)).volume
  rw [isotropic,initial_energy]
  apply eval_ext
  intro x
  simp only [flat_q,pair_rate,delta_trace,hw,one_mul,Metric.ric,HJ.origin_ricci,
    pair_zero,mul_zero,sub_zero,delta_both,rate_pair,map_sub,map_smul,map_ofNat,map_mul,
    smul_eq_mul,map_one,map_pow,show eval x (half R) = 1/2 from rfl]
  ring

theorem iso_vacuum (c b : ℝ) :
    Vacuum c (flat 0) (isotropic c b) ↔ b = 0 ∨ b = -c := by
  constructor
  · intro h
    have e := congrArg (eval (0:Point)) h.energy
    simp only [iso_energy,map_smul,smul_eq_mul,map_one,mul_one,map_zero] at e
    have h₀ : b*(b+c) = 0 := by linarith
    exact (mul_eq_zero.mp h₀).imp_right eq_neg_of_add_eq_zero_left
  intro h
  have he : (g (flat 0)).energy (isotropic c b) (minimal (3*c^2/16)) = 0 := by
    rw [iso_energy]
    rcases h with rfl|rfl <;> simp
  have hd (X : Vec R) : (g (flat 0)).D (isotropic c b) integral X = 0 := by
    rw [isotropic,initial_shift,flat_q]
    have hflux : flux delta (b • (delta : Tensor R)) = 0 := by
      funext i
      rw [flux_scale_right,flux_flat delta_sym]
      simp [divT,delta,apply_ite]
    rw [hflux]
    simp [dot]
  exact ⟨rfl,rfl,rfl,rfl,rfl,he,strong_momentum _ _ rfl hd,
    fun N => by rw [Metric.H,he,mul_zero,map_zero],hd⟩

theorem iso_opposite (hc : c ≠ 0) :
    ¬ Small c 0 (shiftedP c (flat 0) (isotropic c (-c))) := by
  intro h
  have e := h 0 0 0
  have he : 2 / c * (-c) = -2 := by field_simp
  rw [iso_shifted,smul_smul] at e
  change |eval 0 ((((2/c)*Real.exp (-0)*(-c)) • (delta : Tensor R)) 0 0)| ≤ _ at e
  rw [neg_zero,Real.exp_zero,mul_one,he] at e
  norm_num [delta] at e

/-- Removing the branch condition destroys uniqueness at exactly the same
logarithmic scale and with identical readings of every mode. -/
theorem two_branches (hc : c ≠ 0) :
    ∃ w w' : ADM.State R, w ≠ w' ∧ Slice c 0 (flat 0) w ∧ Slice c 0 (flat 0) w' ∧
      Vacuum c (flat 0) w ∧ Vacuum c (flat 0) w' ∧
      Small c 0 (shiftedP c (flat 0) w) ∧ ¬ Small c 0 (shiftedP c (flat 0) w') := by
  have h : Small c 0 (shiftedP c (flat 0) (isotropic c 0)) := by
    intro x i j
    simp [iso_shifted]
  exact ⟨isotropic c 0,isotropic c (-c),fun e => iso_opposite hc (e ▸ h),
    iso_slice _ _,iso_slice _ _,(iso_vacuum _ _).mpr (.inl rfl),
    (iso_vacuum _ _).mpr (.inr rfl),h,iso_opposite hc⟩

#print axioms iso_slice
#print axioms iso_energy
#print axioms iso_vacuum
#print axioms iso_opposite
#print axioms two_branches
end ADM.Quantum.TorusAtlas.Complementary
