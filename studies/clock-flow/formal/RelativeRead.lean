import ClockFlow.RelativeShare

/-! A sharp measurement that distinguishes the two relative states
on the entire data space. It conserves the sum, not either term. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {G W : Obs J} {M : Obs I}

theorem rel_projector (g : legal G) (b : legal W) :
    legal (onlySide (mark G) W) ∧
    balanceCharge G * onlySide (mark G) W = onlySide (mark G) W * balanceCharge G := by
  refine ⟨⟨?_,?_⟩,conserve (charge_herm g.1) (charge_fixed g) W⟩
  · rw [IsHermitian,embed_adj,b.1.eq]
  rw [product (marked_iso g),b.2]

theorem carries (g : legal G) (W : Obs J) :
    balanceCharge G * onlySide (mark G) W = 0 ∧
    onlySide (mark G) W * balanceCharge G = 0 := by
  have a : balanceCharge G * onlySide (mark G) W = 0 := by
    rw [onlySide,← Matrix.mul_assoc,← Matrix.mul_assoc,charge_fixed g,Matrix.zero_mul,
      Matrix.zero_mul]
  exact ⟨a,(conserve (charge_herm g.1) (charge_fixed g) W).symm.trans a⟩

theorem rel_mean (g : legal G) (W E : Obs J) :
    avg (onlySide (mark G) W) (onlySide (mark G) E) = avg W E := by
  rw [avg,product (marked_iso g),trace_eq (marked_iso g),avg]

theorem perfect (h : Images X Y) (d : density M) :
    let T := mark (plane X Y)
    let E := onlySide T (side X)
    legal E ∧ balanceCharge (plane X Y)*E=E*balanceCharge (plane X Y) ∧
      avg (onlySide T (onlySide X M)) E = 1 ∧ avg (onlySide T (onlySide Y M)) E = 0 := by
  have g := plane_legal h
  have b := rel_projector g (side_ok h.left)
  exact ⟨b.1,b.2,(rel_mean g _ _).trans (sided h d).1,(rel_mean g _ _).trans (sided h d).2⟩

theorem rel_click (h : Images X Y) (W : Obs J) :
    let T := mark (plane X Y)
    let E := onlySide T (side X)
    (2:ℂ) • (E * onlySide T W * E) = onlySide T (onlySide X (content X W)) := by
  have k := marked_iso (plane_legal h)
  dsimp only
  rw [product k,product k,← selected_state]
  simp only [onlySide,Matrix.mul_smul,Matrix.smul_mul]

theorem start_product (g : legal G) (a : carriedBy G W) (x y : Bool × J) :
    onlySide (mark G) W x y = if x.1=true ∧ y.1=true then W x.2 y.2 else 0 := by
  have k : onlySide (mark G) W x y = (pin G x.1 * W * (pin G y.1)ᴴ) x.2 y.2 := by
    simp only [onlySide,Matrix.mul_apply,mark,conjTranspose_apply,of_apply]
  have p := supported g a
  rw [k,(marks g _).1.eq]
  cases h : x.1 <;> cases l : y.1 <;>
    simp [pin,Matrix.sub_mul,Matrix.mul_sub,p.1,p.2]

end ClockFlow.RelativeCode
