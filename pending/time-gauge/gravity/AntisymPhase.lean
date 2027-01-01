import AntisymPhaseBracket
import AntisymRead
import ExpandingBranch

/-! # Invariance under local polynomial phase shifts, including both expanding branches -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

structure Admissible (H : R → Op) : Prop where
  second : ∀ r, Twice (H r)
  multiplier : ∀ r s f, ∃ z : ℂ, ∃ a : L, delta H r s f = z • mult a

def dress (k : ℂ) (a : L) (H : R → Op) (r : R) : Op := tilt k a (H r)

variable {H : R → Op}

theorem Admissible.delta (h : Admissible H) (k : ℂ) (a : L) (r s f : R) :
    Antisym.delta (dress k a H) r s f = Antisym.delta H r s f := by
  rw [delta_comm,delta_comm]
  apply tilt_double a (probe f) (H r) (H s) k (h.second r) (h.second s)
  obtain ⟨z,b,hb⟩ := h.multiplier r s f
  rw [← delta_comm,hb,left_smul,position_commute,smul_zero]

theorem Admissible.dressed (h : Admissible H) (k : ℂ) (a : L) :
    Admissible (dress k a H) := by
  refine ⟨fun r => Twice.tilted k a (h.second r),fun r s f => ?_⟩
  rw [h.delta]
  exact h.multiplier r s f

theorem Admissible.cross (h : Admissible H) (k : ℂ) (a : L) (r s f n g : R) :
    Antisym.cross (dress k a H) r s f n g = Antisym.cross H r s f n g := by
  obtain ⟨z,b,hb⟩ := h.multiplier r s f
  rw [Antisym.cross,Antisym.cross,h.delta,hb,act,act,dress,tilt]
  simp only [left_add,left_smul,h.second n a a (probe g),smul_zero,add_zero,right_smul,right_add]
  have hz : br (mult b) (br (br (H n) (mult a)) (mult (probe g))) = 0 := by
    rw [skew,h.second n a (probe g) b]
    exact @neg_zero Op _
  simp only [hz,smul_zero,add_zero]

theorem Admissible.calibration (h : Admissible H) (k : ℂ) (a : L) (r s f n g : R) :
    calibrated (dress k a H) r s f n g = calibrated H r s f n g := by
  simp only [calibrated,measured,h.cross]

theorem scaled_twice (t : ℝ) (u : Interaction) (Λ : ℝ) (r : R) :
    Twice (scaled t u Λ r) := by
  have e (a : L) : mult a = conj t (mult (pull (-t) a)) := by
    rw [conj_mult]
    apply mult_by_value
    intro z
    rw [pull_value,pull_value,path_add,add_neg_cancel,path_zero]
  intro a b d
  rw [e a,e b,e d,scaled,left_smul,left_smul,left_smul,← conj_br,← conj_br,← conj_br,
    Half.halfH_base,left_add,position_commute,add_zero,Half.halfK_double,left_smul,
    position_commute,smul_zero]
  simp only [conj,mul_zero,zero_mul,smul_zero]

theorem scaled_admissible (t : ℝ) (u : Interaction) (Λ : ℝ) :
    Admissible (scaled t u Λ) := by
  refine ⟨scaled_twice t u Λ,fun r s f =>
    ⟨-ex (-4/3*t),field (lie (xi r s) f),?_⟩⟩
  rw [delta_scaled,position,neg_smul (ex _) (mult _),smul_neg (ex _) (mult _)]

theorem phase_cross (t c a : ℝ) (u : Interaction) (Λ : ℝ) (r s f n g : R) :
    cross (phaseNormal t c a u Λ) r s f n g = cross (scaled t u Λ) r s f n g := by
  have h := scaled_admissible t u Λ
  exact ((h.dressed (waveNumber c (2*t)) metric.v).cross
    (waveNumber a (2/3*t)) Conformal.curvature r s f n g).trans (h.cross _ _ r s f n g)

theorem phase_readout (t c a : ℝ) (u : Interaction) (Λ : ℝ) (r s f n g : R) :
    calibrated (phaseNormal t c a u Λ) r s f n g =
      ex (-4/3*t) • mult (metricProbe r s f (n*g)) := by
  rw [← calibrated_eq t u Λ]
  simp only [calibrated,measured,phase_cross]

#print axioms Admissible.cross
#print axioms Admissible.calibration
#print axioms scaled_admissible
#print axioms phase_cross
#print axioms phase_readout
end ADM.Quantum.Response.Antisym
