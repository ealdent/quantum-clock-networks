import TorusCanonicalOneSystem
import TorusCanonicalPure

/-! # A short separation invisible to the two clock momenta -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed flow)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

/-- A displacement has no spatial phase in either driving mode. -/
def SilentShift (S : Scan p b) (y : X) : Prop :=
  angle S.first.mode.1 y = 0 ∧ angle S.second.mode.1 y = 0

private def waveForm (k : Momentum) : X →ₗ[ℝ] ℝ where
  toFun := angle k
  map_add' := ADM.Slice.WaveSharp.angle_add k
  map_smul' r v := by
    simp only [angle,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The conclusion holds for *any* two-mode scan, without fixing either axis.
The patch radius constrains the marked positions of the smearings. -/
theorem transverse (S : Scan p b) (hr : 0 < radius) :
    ∃ y : X, SilentShift S y ∧ y ≠ 0 ∧ ‖y‖ < radius ∧ ‖y‖ < π := by
  let L := (waveForm S.first.mode.1).prod (waveForm S.second.mode.1)
  have hn : LinearMap.ker L ≠ ⊥ := by
    intro h
    have hi := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    change Module.finrank ℝ (Fin 3 → ℝ) ≤ Module.finrank ℝ (ℝ × ℝ) at hi
    norm_num [Module.finrank_pi,Module.finrank_prod] at hi
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hpos := norm_pos_iff.mpr hv0
  let t := (min radius π / 2) / ‖v‖
  have ht : 0 < t := div_pos (half_pos (lt_min hr Real.pi_pos)) hpos
  have hsize : ‖t • v‖ < min radius π := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,show t = _ from rfl,
      div_mul_cancel₀ _ hpos.ne']
    exact half_lt_self (lt_min hr Real.pi_pos)
  have heq : L (t • v) = 0 := by rw [map_smul,LinearMap.mem_ker.mp hv,smul_zero]
  exact ⟨t • v,⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩,
    smul_ne_zero ht.ne' hv0,lt_min_iff.mp hsize⟩

theorem cos_lt {x : ℝ} (hn : x ≠ 0) (hl : |x| < π) : Real.cos x < 1 := by
  rw [← Real.cos_abs,← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨abs_nonneg _,hl.le⟩ (abs_pos.mpr hn)

/-- A diagonal electric component couples to a frequency-one graviton whose
spatial character distinguishes the two centers. -/
theorem separate_line (S : Scan p b) (q : Profile δ') (hr : 0 < radius) :
    ∃ (y : X) (d : Slot) (F : Line q d 1), ‖y‖ < radius ∧ SilentShift S y ∧
      F.mode.1 ≠ S.first.mode.1 ∧ F.mode.1 ≠ S.second.mode.1 ∧
      F.reference 0 ≠ F.reference y := by
  obtain ⟨y,hy,hy0,hy₁,hy₂⟩ := transverse S hr
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy0
  change y j ≠ 0 at hj
  have hm : ∃ i : I, i ≠ j := exists_ne j
  obtain ⟨i,hi⟩ := hm
  have hq : 0 < ADM.Slice.Tidal.pair (q.combine q) (.E i i) (.E i i) (unitWave j) := by
    rw [unitWave_pair _ hi hi]
    exact div_pos (q.combine q).one two_pos
  obtain ⟨k,hk⟩ := signal_of_pair hq
  let F : Line q (.E i i) 1 := ⟨(unitWave j,k),unitWave_ne _,unitWave_freq _,hk⟩
  have hangle : angle F.mode.1 y = y j := by
    change angle (unitWave j) y = y j
    simp [angle,unitWave,ite_mul]
  refine ⟨y,_,F,hy₁,hy,fun he => hj ?_,fun he => hj ?_,?_⟩
  · rw [← hangle,he,hy.1]
  · rw [← hangle,he,hy.2]
  intro he
  have eq := congrArg Complex.re he
  unfold Line.reference at eq
  rw [F.real_part,F.real_part,hangle,show angle F.mode.1 0 = 0 by simp [angle],
    mul_zero,sub_zero,Real.cos_zero,zero_sub,Real.cos_neg] at eq
  have hlt := cos_lt hj (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm y j).trans_lt hy₂)
  exact hlt.ne' (mul_left_cancel₀ F.coupling_ne eq)

#print axioms transverse
#print axioms cos_lt
#print axioms separate_line

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
