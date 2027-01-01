import GowdyVolumeUVDirect
import GowdyArealFree

/-! # Constant fibre unitaries in the momentum representation -/

noncomputable section
namespace ADM.Gowdy.VolumeUVDirect
open MeasureTheory
open History (Kin)
open Product (Op)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The same fibre unitary at every momentum. -/
def constLift (U : Op E) : Op (Kin E) :=
  direct (fun _ => U) (fun _ _ _ => continuousAt_const)

theorem constLift_ae (U : Op E) (x : Kin E) :
    ∀ᵐ k : ℝ, constLift U x k = U (x k) :=
  direct_ae (U := fun _ => U) (fun _ _ _ => continuousAt_const) x

theorem constLift_eq_lift (U : Op E) : constLift U = ArealFree.lift U := by
  ext1 x
  apply Lp.ext
  filter_upwards [constLift_ae U x, ArealFree.lift_ae U x] with k hk hk'
  exact hk.trans hk'.symm

theorem constLift_symm (U : Op E) : (constLift U).symm = constLift U.symm := by
  rw [constLift_eq_lift, constLift_eq_lift, ArealFree.lift_symm]

theorem constLift_comp {U V W : Op E} (h : ∀ y, U (V y) = W y) (x : Kin E) :
    constLift U (constLift V x) = constLift W x := by
  simpa only [constLift_eq_lift] using ArealFree.lift_comp h x

theorem constLift_commute {U V : Op E} (h : ∀ y, U (V y) = V (U y)) (x : Kin E) :
    constLift U (constLift V x) = constLift V (constLift U x) := by
  exact (constLift_comp (U := U) (V := V) (W := U.trans V) h x).trans
    (constLift_comp (U := V) (V := U) (W := U.trans V) (fun _ => rfl) x).symm

theorem constLift_direct {U : Op E} {V : ℝ → Op E} (hv : Regular V)
    (h : ∀ k : ℝ, k ≠ 0 → ∀ y, U (V k y) = V k (U y)) (x : Kin E) :
    constLift U (direct V hv x) = direct V hv (constLift U x) := by
  apply Lp.ext
  have hn : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn, direct_ae hv x, constLift_ae U x, direct_ae hv (constLift U x),
    constLift_ae U (direct V hv x)] with k hk ha hb hc hd
  rw [hd, hc, ha, hb, h k hk]

theorem constLift_W (U : Op E) (a b : ℝ) (x : Kin E) :
    constLift U (ArealFree.W a b x) = ArealFree.W a b (constLift U x) := by
  simpa only [constLift_eq_lift] using (ArealFree.W_lift a b U x).symm

#print axioms constLift
#print axioms constLift_ae
#print axioms constLift_eq_lift
#print axioms constLift_symm
#print axioms constLift_comp
#print axioms constLift_commute
#print axioms constLift_direct
#print axioms constLift_W

end ADM.Gowdy.VolumeUVDirect
