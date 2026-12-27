import Formal.ClockPointerBudget
import Formal.ClockLocalControl

/-!
Attaining every specified choice distribution. Rescale just the
four setting sectors. All relative amplitudes inside each sector
remain fixed. This operation need not be local or unitary.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

open scoped Real
variable (f : Table) (w : Joint X)
def rescale : Joint X := fun i j => (f i.1 j.1 : ℂ) • w i j
def vary (f : Table) : Table := fun k l => f k l - f (!k) l
def evenPart (f : Table) : Table := fun k l => f k l + f (!k) l
def cost (f : Table) := (∑ k, ∑ l, (vary f k l)^2) / 16

theorem commute_scale (M : Experiment X) :
    dress M (rescale f w) = rescale f (dress M w) := by
  have l (g : Table) (z : Joint X) (F : Settings X) :
      flank F (rescale g z) = rescale g (flank F z) := by
    funext i j x
    simp [flank,gate,mix,flip,rescale,yes,no]; ring
  rw [dress,l,left,show reflect (rescale f (flank M.B w)) =
    rescale (transpose f) (reflect (flank M.B w)) from rfl,l]
  rfl

theorem rescaled (k l : Bool) :
    settings (rescale f w) k l = (f k l)^2 * settings w k l := by
  simp only [settings,rescale,scaled,Complex.normSq_ofReal,← mul_sum,sq]

theorem original (M : Experiment X) (r s : Ket Bool) (u : Vector X) (h : weight u = 1) (k l : Bool) :
    settings (preparation (initial fair r) (initial fair s) u) k l = 1/4 := by
  let v := preparation (initial fair r) (initial fair s) u
  have d (A : Experiment X) : settings v k l = 1/4 := by
    rw [← unaltered v A]
    change settings (memory A fair fair r s u) k l = _
    rw [independent _ _ _ _ _ _ _ _ h,uniform,uniform]
    norm_num
  exact d M

variable (M : Experiment X) (r s : Ket Bool) (u : Vector X)

omit [Fintype X] in
theorem even_value (k m l : Bool) : evenPart f k l = evenPart f m l := by
  cases k <;> cases m <;> simp [evenPart,add_comm]

theorem even_free :
    field (initial fair r) (rescale (evenPart f) (preparation (initial fair r) (initial fair s) u))
      = 0 := by
  apply (field_zero ..).mpr
  intro i k j
  simp only [rescale,preparation,smul_smul,even_value f i.1 k.1]
  congr 1
  ring

include M in
theorem paid (h : weight u = 1) :
    field (initial fair r) (rescale f (preparation (initial fair r) (initial fair s) u)) =
      cost f := by
  let z := preparation (initial fair r) (initial fair s) u
  have same (i j : Label) : z (opposite i) j = z i j := by
    simp [z,preparation,same_field]
  have a : rescale f z + mirror (rescale f z) = rescale (evenPart f) z := by
    funext i j
    simp only [rescale,mirror,Pi.add_apply,same,evenPart,Complex.ofReal_add,add_smul]
    rfl
  have b : rescale f z - mirror (rescale f z) = rescale (vary f) z := by
    funext i j
    simp only [rescale,mirror,Pi.sub_apply,same,vary,Complex.ofReal_sub,sub_smul]
    rfl
  have k := parity (rescale f z) r
  rw [a,b,even_free,split_total] at k
  simp only [rescaled,z,original M r s u h,← sum_mul] at k
  unfold cost
  linarith

theorem pay_both (H : Law X) (h : weight u = 1) (g : H.value u = 0) :
    expense (rescale f (memory M fair fair r s u)) M H r s = cost f + cost (transpose f) := by
  let z := preparation (initial fair r) (initial fair s) u
  have d : core (rescale f z) H = 0 := by
    apply (core_zero ..).mpr
    intro i j
    simp only [rescale,z,preparation,smul_smul]
    exact H.closed _ g _
  rw [expense,energy,memory,recorded,commute_scale,recover,bare,d,zero_add,paid _ M _ _ _ h,
    show reflect (rescale f z) = rescale (transpose f) (reflect z) from rfl]
  simp only [z,swapped,paid _ M _ _ _ h]

end ClockNetwork.Notebook
