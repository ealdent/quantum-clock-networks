import SlicePointerProtocol
import SliceLocalFormMetric

/-! # Exact two-time readout of the reduced 01 metric commutator -/
noncomputable section
namespace ADM.Slice.Pointer
open Pair ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate InnerProduct Real
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000


open Quantum Filter Set
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (Launch WaveBounds)
open Motion.Readout (meter speed speed_pos)
open AntiWick.Infinite (neutral vacuum vacuum_unit)
open Sharp.Free (path)
open TorusUnitary (Path)
open NeutralPoint (gain gain_pos)
open LocalForm (metric metric_self)
open Restart (atSlice Near)
variable {s c a p ε T h r t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
attribute [local instance] Quantum.TorusUnitary.Path.realE

section General
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {A B : Op E}

theorem bias_transport (D : Code A) (F : Code B) (P : Path E) (h r t : ℝ) (x : E) :
    bias D F (P.evolve h⁻¹ r t) x = (⟪A x,atSlice P h r t B x⟫_ℂ).im := by
  have hi := (P.evolve h⁻¹ r t).inner_map_map (A x) (atSlice P h r t B x)
  rw [Path.evolve_apply,Path.evolve_apply,atSlice,mul_apply,mul_apply,P.U_inverse] at hi
  rw [bias_eq]
  exact congrArg Complex.im hi

theorem bias_heisenberg (D : Code A) (F : Code B) (P : Path E) (h r t : ℝ) (v : E) :
    bias D F (P.evolve h⁻¹ r t) (P.U h⁻¹ 0 r v) =
      (⟪view P h A r v, view P h B t v⟫_ℂ).im := by
  rw [bias_transport,← Restart.view_atSlice P h r t B,view,view]
  simp only [mul_apply]
  exact congrArg Complex.im ((P.evolve h⁻¹ r 0).inner_map_map _ _).symm

theorem commutator (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (v : E) :
    ⟪v,(A*B-B*A) v⟫_ℂ = (2:ℂ) * Complex.I * ((⟪A v,B v⟫_ℂ).im : ℂ) := by
  rw [Reduction.comm_form ha hb,← inner_conj_symm (B v) (A v)]
  generalize ⟪A v,B v⟫_ℂ = z
  apply Complex.ext <;> simp
  ring

end General

/-- Two settings of the same fixed contraction, used at both ends. -/
def settings (a : ℝ) (ρ : TorusQuantum.Width) (h : ℝ) : Code (meter a ρ 2 h) :=
  encode (Motion.Readout.hermitian _ _ _ _) (Motion.Readout.contraction _ _ _ _)

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h r t : ℝ)

/-- Actual first port probability on a normalized input at time r. -/
def port (x : ↥neutral) :=
  yes (settings a ρ h) (settings a ρ h) ((path β ρ w h).evolve h⁻¹ r t) x

/-- Signed difference of the two port probabilities. -/
def signal (x : ↥neutral) :=
  bias (settings a ρ h) (settings a ρ h) ((path β ρ w h).evolve h⁻¹ r t) x

theorem port_law {x : ↥neutral} (hx : ‖x‖ = 1) :
    port β ρ w h r t x ∈ Icc (0:ℝ) 1 ∧
      signal β ρ w h r t x = 2 * port β ρ w h r t x - 1 := by
  have hl := laws (settings a ρ h) (settings a ρ h) ((path β ρ w h).evolve h⁻¹ r t) x
  rw [hx,one_pow] at hl
  refine ⟨⟨hl.1,?_⟩,?_⟩
  · unfold port
    linarith only [hl.2.1,hl.2.2]
  · rw [signal,bias_yes,hx,one_pow]; rfl

theorem signal_at (x : ↥neutral) :
    signal β ρ w h r t x =
      (⟪meter a ρ 2 h x,atSlice (path β ρ w h) h r t (meter a ρ 2 h) x⟫_ℂ).im :=
  bias_transport _ _ _ _ _ _ _

/-- The measured contrast is exactly a commutator matrix element.
The calibration gain comes from the physical spatial 01 entry. -/
theorem signal_metric (v : ↥neutral) :
    let G := metric β ρ w h
    let x := (path β ρ w h).U h⁻¹ 0 r v
    ((gain s a r * gain s a t : ℝ) : ℂ) * ⟪v,(G r * G t - G t * G r) v⟫_ℂ =
      (2:ℂ) * Complex.I * (signal β ρ w h r t x : ℂ) := by
  dsimp only
  rw [commutator (metric_self _ _ _ _ _) (metric_self _ _ _ _ _),signal,bias_heisenberg]
  change _ = (2:ℂ) * Complex.I * ((⟪Kick.future β ρ w 2 h r v,
    Kick.future β ρ w 2 h t v⟫_ℂ).im : ℂ)
  rw [← NeutralPoint.evolved_entry_eq β ρ w h r 0,← NeutralPoint.evolved_entry_eq β ρ w h t 0,
    smul_apply,smul_apply,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.im_ofReal_mul,Complex.im_ofReal_mul,LocalForm.metric,LocalForm.metric]
  push_cast
  ring

theorem signal_norm (v : ↥neutral) :
    let G := metric β ρ w h
    let x := (path β ρ w h).U h⁻¹ 0 r v
    gain s a r * gain s a t * ‖⟪v,(G r * G t - G t * G r) v⟫_ℂ‖ =
      2 * |signal β ρ w h r t x| := by
  have eq := congrArg norm (signal_metric β ρ w h r t v)
  dsimp only at eq ⊢
  rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (mul_pos (gain_pos s r w.pos) (gain_pos s t w.pos)).le,
    norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_ofNat] at eq

#print axioms bias_heisenberg
#print axioms port_law
#print axioms signal_metric
#print axioms signal_norm
end ADM.Slice.Pointer
