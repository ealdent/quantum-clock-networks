import SliceKickPacket

/-! # A fixed mixture of physical preparations, independent of query and observable -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End neutral vacuum)
open Motion.Readout (meter detector hermitian contraction)
variable {a h r p : ℝ} {j : Fin 5} {ρ : TorusQuantum.Width}


def entry (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) (r : ℝ) : ℂ :=
  ⟪packet ρ j h (r*p), B (packet ρ j h (r*p))⟫_ℂ

theorem continuous_entry (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) :
    Continuous (entry ρ j h p B) := by
  have hp : Continuous (packet ρ j h) := continuous_iff_continuousAt.mpr
    fun r => (packet_deriv ρ j h r).continuousAt
  have hq := hp.comp (continuous_id.mul (continuous_const (y:=p)))
  exact hq.inner (𝕜:=ℂ) (B.continuous.comp hq)

theorem entry_bound (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) (r : ℝ) :
    ‖entry ρ j h p B r‖ ≤ ‖B‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [packet_norm,one_mul]
  exact (B.le_opNorm _).trans_eq (by rw [packet_norm,mul_one])

/-- Select one momentum uniformly between zero and p, independently of the time. -/
def mixture (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) : End →ₗ[ℂ] ℂ where
  toFun B := ∫ r in (0:ℝ)..1, entry ρ j h p B r
  map_add' B D := by
    rw [← intervalIntegral.integral_add
      ((continuous_entry ρ j h p B).intervalIntegrable _ _)
      ((continuous_entry ρ j h p D).intervalIntegrable _ _)]
    simp only [entry,ContinuousLinearMap.add_apply,inner_add_right]
  map_smul' b B := by
    rw [RingHom.id_apply,← intervalIntegral.integral_smul]
    simp only [entry,ContinuousLinearMap.smul_apply,inner_smul_right,smul_eq_mul]

@[simp] theorem mixture_one (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) :
    mixture ρ j h p 1 = 1 := by
  change (∫ r in (0:ℝ)..1, entry ρ j h p 1 r) = _
  have he (r : ℝ) : entry ρ j h p 1 r = 1 := by
    rw [entry,ContinuousLinearMap.one_apply,inner_self_eq_norm_sq_to_K (𝕜:=ℂ),packet_norm]
    norm_num
  simp_rw [he]
  rw [intervalIntegral.integral_const,sub_zero,one_smul]

theorem mixture_pos (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End)
    (hp : ∀ x, 0 ≤ (⟪x, B x⟫_ℂ).re) :
    0 ≤ (mixture ρ j h p B).re := by
  change 0 ≤ Complex.reCLM (∫ r in (0:ℝ)..1, entry ρ j h p B r)
  rw [← Complex.reCLM.intervalIntegral_comp_comm
    ((continuous_entry ρ j h p B).intervalIntegrable _ _)]
  exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => hp _)

theorem mixture_bound (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) :
    ‖mixture ρ j h p B‖ ≤ ‖B‖ := by
  change ‖∫ r in (0:ℝ)..1, entry ρ j h p B r‖ ≤ _
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r _ => entry_bound ρ j h p B r)).trans_eq (by simp)

def primitive (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) (r : ℝ) :=
  ∫ x in (0:ℝ)..r, (entry ρ j h p B x).im

theorem primitive_deriv (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) (r : ℝ) :
    HasDerivAt (primitive ρ j h p B) (entry ρ j h p B r).im r := by
  have hc : Continuous (fun r => (entry ρ j h p B r).im) :=
    Complex.continuous_im.comp (continuous_entry ρ j h p B)
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

@[simp] theorem primitive_zero (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) :
    primitive ρ j h p B 0 = 0 := by simp [primitive]

@[simp] theorem primitive_one (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) :
    primitive ρ j h p B 1 = (mixture ρ j h p B).im :=
  Complex.imCLM.intervalIntegral_comp_comm ((continuous_entry ρ j h p B).intervalIntegrable _ _)

/-- The imaginary part of the ensemble response is achieved by one pure coherent input. -/
theorem mixture_witness (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) :
    ∃ r ∈ Ioo (0:ℝ) 1, (entry ρ j h p B r).im = (mixture ρ j h p B).im := by
  have hd := primitive_deriv ρ j h p B
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  exact ⟨r,hr,by simpa using he⟩

#print axioms mixture_one
#print axioms mixture_pos
#print axioms mixture_bound
#print axioms mixture_witness
end ADM.Slice.Kick
