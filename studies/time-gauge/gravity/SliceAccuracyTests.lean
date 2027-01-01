import SliceAccuracyNormal
import SliceAccuracyProbe

/-! # A finite test for exact closure on every section -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}
variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}

variable {D : Device ι} {d : Finset (Test F)} {δ : ℝ}

/-- One probe checks the whole quantum fiber. No general section or
other velocity field is tested. The area factor removes the scale h. -/
def Accurate (d : Finset (Test F)) (D : Device ι) (i₀ : ι) (h δ : ℝ) : Prop :=
  ∀ T ∈ d, ∀ v : D.H, ‖residual T D.effect i₀ h v‖ ≤ h^2 * δ * ‖v‖

def Spans (d : Finset (Test F)) : Prop :=
  ∀ T : Test F, raw T ∈ Submodule.span ℝ (raw '' (↑d : Set (Test F)))

theorem Accurate.fits (he : Accurate d D i₀ h δ) (hh : h ≠ 0) (hδ : 0 ≤ δ) :
    Fits (raw '' (↑d : Set (Test F))) D δ := by
  rintro _ ⟨T,hT,rfl⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro v
  have e := he T hT v
  rw [residual_norm D.total,mul_assoc] at e
  exact le_of_mul_le_mul_left e (sq_pos_of_ne_zero hh)

theorem Fits.accurate (he : Fits (raw '' (↑d : Set (Test F))) D δ) (i₀ : ι) (h : ℝ) :
    Accurate d D i₀ h δ := by
  intro T hT v
  rw [residual_norm D.total,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
  exact ((action D.effect (raw T)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (he _ ⟨T,hT,rfl⟩) (norm_nonneg _))

theorem Spans.all (hd : Spans d) (T : Test F) :
    raw T ∈ Controlled (raw '' (↑d : Set (Test F))) 0 :=
  (Submodule.span_le.mpr (fun _ hx => sampled hx)) (hd T)

theorem exact_control (hx : x ∈ Controlled R k) (he : Fits R D 0) :
    action D.effect x = 0 := by
  obtain ⟨C,hC,hb⟩ := control_iff.mp hx
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let t := min 1 (‖action D.effect x‖ / (2*C))
  have ht : 0 < t := lt_min one_pos (div_pos hp (by positivity))
  have hi : t * (2*C) ≤ ‖action D.effect x‖ :=
    (le_div_iff₀ (by positivity : 0 < 2*C)).mp (min_le_right _ _)
  have hu := hb D t ht (min_le_left _ _)
    (fun y hy => (he y hy).trans (pow_nonneg ht.le _))
  linarith

theorem Spans.exact_iff (hd : Spans d) (hh : h ≠ 0) :
    Accurate d D i₀ h 0 ↔ Ensemble.Exact F i₀ D.effect h := by
  constructor
  · intro he
    apply (Cone.exact_iff D.self D.pos D.total hh).mpr
    intro i j hne
    by_contra hn
    have hx := exact_control (between hd.all hn) (he.fits hh le_rfl)
    rw [action_pick] at hx
    exact hne hx
  · intro he T _ v
    have hp := he.pulse T.k
    dsimp only [Ensemble.Pulse] at hp
    dsimp only [residual]
    rw [hp,sub_self,norm_zero,mul_zero,zero_mul]
#print axioms Accurate.fits
#print axioms Fits.accurate
#print axioms Spans.all
#print axioms exact_control
#print axioms Spans.exact_iff

end Accuracy

end ADM.Slice
