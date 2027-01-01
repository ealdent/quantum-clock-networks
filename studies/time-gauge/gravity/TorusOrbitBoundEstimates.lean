import TorusOrbitBoundPoisson
import TorusOrbitBoundRapid
import TorusSmoothDominated

/-! # Uniform clip bounds, in physical units -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {K : Set ChartState} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

variable {L N : Differential} {i : Site} {x p : Slots} {J B : ℝ}

def ClipBound (a J : ℝ) : Prop :=
  (∀ x, ‖fderiv ℝ (circularClip a) x‖ ≤ J) ∧ (∀ x, ‖deriv (single a) x‖ ≤ J)

theorem ClipBound.plane (h : ClipBound a J) (x : Plane) (k : Fin 2) :
    ‖fderiv ℝ (circularClip a) x (planeAxis k)‖ ≤ J := by
  have hk : ‖planeAxis k‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro l
    by_cases he : l = k
    · subst l
      simp [planeAxis]
    simp [planeAxis,he]
  have hn : 0 ≤ J := (norm_nonneg _).trans (h.1 x)
  exact ((fderiv ℝ (circularClip a) x).le_of_opNorm_le (h.1 x) _).trans
    (mul_le_of_le_one_right hn hk)

theorem ClipBound.shear (h : ClipBound a J) (x : Slots) (g : Fin 5) :
    ‖clipSingle a x g‖ ≤ J * ‖shearUnit g‖ := by
  rw [clipSingle,norm_smul]
  exact mul_le_mul_of_nonneg_right (h.2 _) (norm_nonneg _)

theorem ClipBound.wave (h : ClipBound a J) (x : Slots) (i : Site) (k : Fin 2) :
    ‖waveVector a x i k‖ ≤ ‖lineLift i‖ * J :=
  ((lineLift i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.plane _ _) (norm_nonneg _))

theorem TestsWave.applied (h : TestsWave L i B) (hj : ClipBound a J) (x : Slots)
    (k : Fin 2) :
    |L (0,waveVector a x i k,0)| ≤ 2*J*B ∧
    |L (0,0,waveVector a x i k)| ≤ 2*J*B := by
  let r := fderiv ℝ (circularClip a) (x.2 i) (planeAxis k)
  have hr (b : Fin 2) : |r b| ≤ J :=
    (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm r b).trans (hj.plane _ _))
  have hx : ((0,waveVector a x i k,0) : ChartState) =
      r 0 • ((0,wave i 0,0) : ChartState) + r 1 • ((0,wave i 1,0) : ChartState) := by
    simp [r,waveVector,clipLine,lineLift]
  have hp : ((0,0,waveVector a x i k) : ChartState) =
      r 0 • ((0,0,wave i 0) : ChartState) + r 1 • ((0,0,wave i 1) : ChartState) := by
    simp [r,waveVector,clipLine,lineLift]
  have hm {l m : ℝ} (hl : |l| ≤ B) (hm : |m| ≤ B) :
      |r 0*l + r 1*m| ≤ 2*J*B := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hj' := (abs_nonneg _).trans (hr 0)
    exact (add_le_add (mul_le_mul (hr 0) hl (abs_nonneg _) hj')
      (mul_le_mul (hr 1) hm (abs_nonneg _) hj')).trans (by linarith)
  rw [hx,hp]
  simp only [map_add,map_smul,smul_eq_mul]
  exact ⟨hm (h 0).1 (h 1).1,hm (h 0).2 (h 1).2⟩

theorem dar_estimate {Y P : Coord} {M : ℝ}
    (hx : |L (0,Y,0)| ≤ B) (hp : |L (0,0,P)| ≤ B)
    (hh : |N (0,Y,0)| ≤ M) (hv : |N (0,0,P)| ≤ M) :
    |dar L N Y P| ≤ 2 * B * M := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hb := (abs_nonneg _).trans hx
  exact (add_le_add (mul_le_mul hx hv (abs_nonneg _) hb)
    (mul_le_mul hp hh (abs_nonneg _) hb)).trans (by linarith)

theorem waveDar_estimate {M : ℝ} (h : TestsWave L i B) (k : TestsWave N i M)
    (hj : ClipBound a J) (x p : Slots) :
    |waveDar a x p L N i| ≤ 16 * J^2 * B * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun b _ => dar_estimate (h.applied hj x b).1
    (h.applied hj p b).2 (k.applied hj x b).1 (k.applied hj p b).2).trans ?_
  rw [Fin.sum_univ_two]
  linarith

#print axioms waveDar_estimate
end ADM.Quantum.Osgood
