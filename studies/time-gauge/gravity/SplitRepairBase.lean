import SplitCenter
import SplitGravity

/-! # Replacing the constant part of the spatial generator -/
noncomputable section
namespace ADM.SplitADM
open SplitLimit SplitWick TorusSpace Finset
open SplitWick.Domain.Spatial (Translation)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- Projection onto the constant vector fields by the torus mean. -/
def meanShift : Vec R →ₗ[ℝ] Vec R where
  toFun X i := avg (X i) • (1:R)
  map_add' X Y := by
    funext i
    simp only [Pi.add_apply,map_add,add_smul]
  map_smul' a X := by
    funext i
    simp only [Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,mul_smul]

theorem meanShift_apply (X : Vec R) (i : I) :
    meanShift X i = avg (X i) • (1:R) := rfl

theorem meanShift_translation (X : Vec R) : Translation (meanShift X) := by
  intro i
  simp only [meanShift_apply,map_smul,avg_one,smul_eq_mul,mul_one]

theorem meanShift_eq {X : Vec R} (h : Translation X) : meanShift X = X :=
  funext fun i => (h i).symm

theorem meanShift_sub (X : Vec R) : meanShift (X - meanShift X) = 0 := by
  rw [map_sub,meanShift_eq (meanShift_translation X),sub_self]

/-- Keep the original point splitting for the mean-zero part only. -/
def shiftFix (X : Vec R) : E :=
  .add (shift (X - meanShift X)) (centered (meanShift X))

def DFix (X : Vec R) : SplitLimit.Tree Slot := .leaf (shiftFix X)

theorem val_shiftFix (x : Data) (X : Vec R) : val x (shiftFix X) = val x (shift X) := by
  change val x (shift (X - meanShift X)) + val x (centered (meanShift X)) = _
  have hd : lie chart (X - meanShift X) (metric x) =
      lie chart X (metric x) - lie chart (meanShift X) (metric x) := by
    funext i j
    simp only [lie,Pi.sub_apply,map_sub,sub_mul,mul_sub,←sum_sub_distrib]
    refine sum_congr rfl fun _ _ => ?_
    abel
  rw [val_centered x (meanShift_translation X),val_shift,val_shift,val_shift,hd,pair_sub,
    sub_add_cancel]

theorem shiftFix_continuum (X : Vec R) : (DFix X).continuum = (D X).continuum := by
  funext x
  exact congrArg avg (val_shiftFix x X)

theorem DC_fix (X : Vec R) (f : R) :
    (Tree.fork (DFix X) (C f)).continuum = (C (lapseRate X f)).continuum :=
  (Tree.fork_congr (shiftFix_continuum X) rfl).trans (DC X f)

theorem DD_fix (X Y : Vec R) :
    (Tree.fork (DFix X) (DFix Y)).continuum = (DFix (chart.br X Y)).continuum :=
  (Tree.fork_congr (shiftFix_continuum X) (shiftFix_continuum Y)).trans
    ((DD X Y).trans (shiftFix_continuum _).symm)

#print axioms meanShift
#print axioms meanShift_apply
#print axioms meanShift_translation
#print axioms meanShift_eq
#print axioms meanShift_sub
#print axioms shiftFix
#print axioms DFix
#print axioms val_shiftFix
#print axioms shiftFix_continuum
#print axioms DC_fix
#print axioms DD_fix
end ADM.SplitADM
