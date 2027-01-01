import TorusCanonicalAutonomousPanel
/-! # The passive camera is an orthogonal projection-valued measurement -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι τ : Type} [Fintype ι]
  {A : ι → Type} [∀ i, Fintype (A i)]
variable (φ : Type) [Fintype φ] (label : ∀ j, A j → τ)

open scoped Classical

theorem screen_self (o : τ) : IsSelfAdjoint (screen φ label o) :=
  stack_self fun _ => mask_self label o

theorem screen_mul (a b : τ) :
    screen φ label a * screen φ label b = if a = b then screen φ label a else 0 := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  change (mask label a * mask label b) (x i) = _
  rw [mask_mul]
  split <;> rfl

theorem screen_total [Fintype τ] : ∑ o, screen φ label o = 1 := by
  unfold screen
  rw [stack_sum (fun _ : φ => mask label)]
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  exact DFunLike.congr_fun (mask_total label) (x i)

theorem screen_born (x : Panel φ A) (o : τ) :
    (⟪x,screen φ label o x⟫_ℂ).re = ‖screen φ label o x‖^2 := by
  have he : screen φ label o (screen φ label o x) = screen φ label o x :=
    DFunLike.congr_fun ((screen_mul φ label o o).trans (if_pos rfl)) x
  have ht := (screen_self φ label o).isSymmetric x (screen φ label o x)
  change ⟪screen φ label o x,screen φ label o x⟫_ℂ =
    ⟪x,screen φ label o (screen φ label o x)⟫_ℂ at ht
  rw [he] at ht
  rw [←ht]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

#print axioms screen_self
#print axioms screen_mul
#print axioms screen_total
#print axioms screen_born

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
