import TorusGravitonOpQuadratic
import TorusGravitonOpWeight

/-! # Exact spectator cancellation and a quantitative paired commutator -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (law analyze operator_inner weak_integrable)
open Fluct (rise rise_nonneg)
variable {i : Site} {F C : Probe AllMode} {h k t : ℝ}

private def freeze (i : Site) (F : Probe AllMode) : Probe AllMode where
  value z := F.value (erase i z)
  measurable := by
    have hm (p : AllMode) : Measurable (fun z : AllMode → ℂ => Function.update z p 0) :=
      (measurable_update' (a:=p) (X:=fun _ => ℂ)).comp (measurable_id.prodMk measurable_const)
    exact F.measurable.comp ((hm (right i)).comp (hm (left i)))
  cap := F.cap
  bounded _ := F.bounded _

private theorem freeze_left (i : Site) (F : Probe AllMode) (z : AllMode → ℂ) (w : ℂ) :
    (freeze i F).value (Function.update z (left i) w) = (freeze i F).value z := by
  simp only [freeze,erase,Function.update_idem]

private theorem freeze_right (i : Site) (F : Probe AllMode) (z : AllMode → ℂ) (w : ℂ) :
    (freeze i F).value (Function.update z (right i) w) = (freeze i F).value z := by
  simp only [freeze,erase]
  rw [Function.update_comm (β:=fun _ : AllMode => ℂ) (distinct i).symm w 0,Function.update_idem]

private def oneSide (i : Site) (F : Probe AllMode) (h k t : ℝ) (n m : ℕ) (x : Space) :=
  ⟪x,F.op (E i n m x)⟫_ℂ - ⟪x,(freeze i F).op (E i n m x)⟫_ℂ -
    (h:ℂ) * ⟪x,formImage i k t n m x⟫_ℂ

private theorem oneSide_bound (hc : ∀ z, 0 ≤ C.value z)
    (hl : ∀ z w, C.value (Function.update z (left i) w) = C.value z)
    (hr : ∀ z w, C.value (Function.update z (right i) w) = C.value z)
    (hf : ∀ z, |F.value z - F.value (erase i z) - h * form k t (z (left i)) (z (right i))| ≤
      (1 + ‖z (left i)‖^4 + ‖z (right i)‖^4) * C.value z)
    (n m : ℕ) (x : Space) :
    ‖oneSide i F h k t n m x‖ ≤ (1 + rise n 4 + rise n 4) * expect C.op x := by
  have h1 (G : Probe AllMode) := weak_integrable G.value G.measurable G.bounded x (E i n m x)
  have h2 := (formImage_integrable i k t n m x x).const_mul (h:ℂ)
  have he := E_weighted (f:=fun z => F.value z - F.value (erase i z) -
      h * form k t (z (left i)) (z (right i))) hc hl hr hf n m x
  refine le_trans (le_of_eq (congrArg norm ?_)) he
  rw [oneSide,Probe.op,Probe.op,operator_inner,operator_inner,formImage_form,
    ← integral_sub (h1 F) (h1 (freeze i F)),← integral_const_mul,
    ← integral_sub ((h1 F).sub' (h1 (freeze i F))) h2]
  apply integral_congr_ae
  filter_upwards with z
  simp only [freeze,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

private theorem move_left (i : Site) (F : Probe AllMode) (n m : ℕ) (x : Space) :
    conj ⟪x,F.op (E i m n x)⟫_ℂ = ⟪x,E i n m (F.op x)⟫_ℂ := by
  rw [inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right F.op,F.symmetric.adjoint_eq,
    ← ContinuousLinearMap.adjoint_inner_right,E_adjoint]

private theorem oneSide_sub (i : Site) (F : Probe AllMode) (h k t : ℝ)
    (n m : ℕ) (x : Space) :
    oneSide i F h k t n m x - conj (oneSide i F h k t m n x) =
      ⟪x,(F.op * E i n m - E i n m * F.op) x⟫_ℂ -
        (h:ℂ) * (⟪x,formImage i k t n m x⟫_ℂ - conj ⟪x,formImage i k t m n x⟫_ℂ) := by
  have hz : (freeze i F).op (E i n m x) = E i n m ((freeze i F).op x) := by
    rw [← ContinuousLinearMap.mul_apply,E_commutes (freeze_left i F) (freeze_right i F),
      ContinuousLinearMap.mul_apply]
  rw [oneSide,oneSide,map_sub,map_sub,map_mul,Complex.conj_ofReal,move_left,move_left,hz,
    ContinuousLinearMap.sub_apply,inner_sub_right,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply]
  ring

def unitCost (n m : ℕ) : ℝ := (1 + rise n 4 + rise n 4) + (1 + rise m 4 + rise m 4)

theorem unitCost_nonneg (n m : ℕ) : 0 ≤ unitCost n m := by
  have hn := rise_nonneg n 4
  have hm := rise_nonneg m 4
  unfold unitCost
  positivity

/-- A quartic symbol estimate suffices on the full space, including vectors
entangled with an arbitrary number of spectator modes. -/
theorem unit_commutator_bound (hc : ∀ z, 0 ≤ C.value z)
    (hl : ∀ z w, C.value (Function.update z (left i) w) = C.value z)
    (hr : ∀ z w, C.value (Function.update z (right i) w) = C.value z)
    (hf : ∀ z, |F.value z - F.value (erase i z) - h * form k t (z (left i)) (z (right i))| ≤
      (1 + ‖z (left i)‖^4 + ‖z (right i)‖^4) * C.value z)
    (n m : ℕ) (x : Space) :
    ‖⟪x,(F.op * E i n m - E i n m * F.op) x⟫_ℂ -
      (h:ℂ) * (⟪x,formImage i k t n m x⟫_ℂ - conj ⟪x,formImage i k t m n x⟫_ℂ)‖ ≤
      unitCost n m * expect C.op x := by
  rw [← oneSide_sub,unitCost,add_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_conj]
  exact add_le_add (oneSide_bound hc hl hr hf n m x) (oneSide_bound hc hl hr hf m n x)

#print axioms unitCost_nonneg
#print axioms unit_commutator_bound

end ADM.Quantum.Osgood.Pair
