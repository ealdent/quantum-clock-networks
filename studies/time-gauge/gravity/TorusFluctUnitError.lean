import TorusFluctUnitWeight
import TorusFluctUnitEven

/-! # The spectator part cancels exactly in the commutator -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open AntiWick.Infinite (law analyze operator_inner weak_integrable)

private def freezeSlot (i : AllMode) (F : Probe AllMode) : Probe AllMode where
  value z := F.value (Function.update z i 0)
  measurable := F.measurable.comp ((measurable_update' (a:=i) (X:=fun _ => ℂ)).comp
    (measurable_id.prodMk measurable_const))
  cap := F.cap
  bounded _ := F.bounded _

private theorem freeze_independent (i : AllMode) (F : Probe AllMode) (z : AllMode → ℂ) (w : ℂ) :
    (freezeSlot i F).value (Function.update z i w) = (freezeSlot i F).value z := by
  simp only [freezeSlot,Function.update_idem]

private def slotError (i : AllMode) (F : Probe AllMode) (a : ℝ) (p m : ℕ) (x : Space) :=
  ⟪x,F.op (E i p m x)⟫_ℂ - ⟪x,(freezeSlot i F).op (E i p m x)⟫_ℂ -
    (a:ℂ) * ⟪x,shearImage i p m x⟫_ℂ

private theorem slotError_bound {i : AllMode} {F C : Probe AllMode} {a : ℝ} {k : ℕ}
    (hc : ∀ z, 0 ≤ C.value z) (hi : ∀ z w, C.value (Function.update z i w) = C.value z)
    (hf : ∀ z, |F.value z - F.value (Function.update z i 0) - a * (2 * (z i).im^2)| ≤
      (1 + ‖z i‖^k) * C.value z)
    (p m : ℕ) (x : Space) :
    ‖slotError i F a p m x‖ ≤ (1 + rise p k) * expect C.op x := by
  have h1 (G : Probe AllMode) := weak_integrable G.value G.measurable G.bounded x (E i p m x)
  have h2 := (shearImage_integrable i p m x x).const_mul (a:ℂ)
  have he := E_weighted (f:=fun z => F.value z - F.value (Function.update z i 0) -
      a * (2 * (z i).im^2)) hc hi hf p m x
  refine le_trans (le_of_eq (congrArg norm ?_)) he
  rw [slotError,Probe.op,Probe.op,operator_inner,operator_inner,shearImage_form,
    ← integral_sub (h1 F) (h1 (freezeSlot i F)),← integral_const_mul,
    ← integral_sub ((h1 F).sub' (h1 (freezeSlot i F))) h2]
  apply integral_congr_ae
  filter_upwards with z
  simp only [freezeSlot,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

private theorem slot_left (i : AllMode) (F : Probe AllMode) (p m : ℕ) (x : Space) :
    conj ⟪x,F.op (E i m p x)⟫_ℂ = ⟪x,E i p m (F.op x)⟫_ℂ := by
  rw [inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right F.op,F.symmetric.adjoint_eq,
    ← ContinuousLinearMap.adjoint_inner_right,E_adjoint]

private theorem slotError_sub (i : AllMode) (F : Probe AllMode) (a : ℝ)
    (p m : ℕ) (x : Space) :
    slotError i F a p m x - conj (slotError i F a m p x) =
      ⟪x,(F.op * E i p m - E i p m * F.op) x⟫_ℂ -
        (a:ℂ) * (⟪x,shearImage i p m x⟫_ℂ - conj ⟪x,shearImage i m p x⟫_ℂ) := by
  have hz : (freezeSlot i F).op (E i p m x) = E i p m ((freezeSlot i F).op x) := by
    rw [← ContinuousLinearMap.mul_apply,E_commutes (freeze_independent i F),
      ContinuousLinearMap.mul_apply]
  rw [slotError,slotError,map_sub,map_sub,map_mul,Complex.conj_ofReal,slot_left,slot_left,hz,
    ContinuousLinearMap.sub_apply,inner_sub_right,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply]
  ring

/-- Explicit two-sided error before specializing to the even occupations. -/
theorem slot_commutator {i : AllMode} {F C : Probe AllMode} {a : ℝ} {k : ℕ}
    (hc : ∀ z, 0 ≤ C.value z) (hi : ∀ z w, C.value (Function.update z i w) = C.value z)
    (hf : ∀ z, |F.value z - F.value (Function.update z i 0) - a * (2 * (z i).im^2)| ≤
      (1 + ‖z i‖^k) * C.value z)
    (p m : ℕ) (x : Space) :
    ‖⟪x,(F.op * E i p m - E i p m * F.op) x⟫_ℂ -
      (a:ℂ) * (⟪x,shearImage i p m x⟫_ℂ - conj ⟪x,shearImage i m p x⟫_ℂ)‖ ≤
      ((1 + rise p k) + (1 + rise m k)) * expect C.op x := by
  rw [← slotError_sub,add_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_conj]
  exact add_le_add (slotError_bound hc hi hf p m x) (slotError_bound hc hi hf m p x)

#print axioms slot_commutator

end ADM.Quantum.Osgood.Fluct
