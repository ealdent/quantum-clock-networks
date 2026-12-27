import Formal.ClockInterveneFrontierBasis

/-! A single pair of local projective measurements in conjugate bases. Neither apparatus needs the other outcome or the subsequent false-positive threshold. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype X] (G : X → ℝ)

def localTest (f : Table X) (a : Renew.Frame f) : Detector X X where
  E r := outer (f r)
  pos r := ⟨Unit,inferInstance,fun i _ => f r i,by simp [outer]⟩
  full := by
    funext i j
    simp only [sum_apply,outer,a.cols]

def mirror (f : Table X) : Table X := fun i j => conj (f i j)

theorem reflected {f : Table X} (a : Renew.Frame f) : Renew.Frame (mirror f) := by
  constructor
  · intro i j
    simp only [mirror,starRingEnd_self_apply,mul_comm (conj _) (f j _),a.rows]
    simp [diagOne,eq_comm]
  intro i j
  simp only [mirror,starRingEnd_self_apply,mul_comm (conj _) (f _ j),a.cols]
  simp [diagOne,eq_comm]

def lina := localTest (basis G) (frame G)
def maxLab := localTest (mirror (basis G)) (reflected (frame G))

theorem fixed_lina : Bridge.conserving G (lina G) := by
  intro r i j h
  by_cases a : G r = G i
  · have b : G r ≠ G j := fun e => h (a.symm.trans e)
    simp [lina,localTest,outer,outside G b]
  simp [lina,localTest,outer,outside G a]

theorem fixed_max : Bridge.conserving G (maxLab G) := by
  intro r i j h
  by_cases a : G r = G i
  · have b : G r ≠ G j := fun e => h (a.symm.trans e)
    simp [maxLab,localTest,outer,mirror,outside G b]
  simp [maxLab,localTest,outer,mirror,outside G a]

def joint (U V : Detector X X) : Detector (Duo X) (Duo X) where
  E r := tensor (U.E r.1) (V.E r.2)
  pos r := times_pos (lift_pos (U.pos r.1) Prod.fst) (lift_pos (V.pos r.2) Prod.snd)
  full := by
    funext i j
    simp only [sum_apply,Fintype.sum_prod_type,tensor,withProgram,← mul_sum,← sum_mul,
      Bridge.complete]
    simp only [diagOne,Prod.ext_iff]
    split_ifs <;> first | tauto | simp

def detector := joint (lina G) (maxLab G)

theorem product_read (q x y : Duo X) :
    (detector G).E q x y =
      (lina G).E q.1 x.1 y.1 * (maxLab G).E q.2 x.2 y.2 := rfl

theorem projective (r s : Duo X) (i j : Duo X) :
    ∑ z, (detector G).E r i z * (detector G).E s z j =
      if r = s then (detector G).E r i j else 0 := by
  have h (f : Table X) (a : Renew.Frame f) (r s i j : X) :
      (∑ z, (localTest f a).E r i z * (localTest f a).E s z j) =
        if r = s then (localTest f a).E r i j else 0 := by
    have t := Renew.projectors a j i s r
    convert t using 1
    · exact sum_congr rfl fun z _ => by simp only [localTest,outer,Renew.measure]; ring
    by_cases e : r = s
    · simp [e,localTest,outer,Renew.measure,mul_comm]
    simp [e,Ne.symm e]
  simp only [Fintype.sum_prod_type,product_read]
  have a (x y : X) := mul_mul_mul_comm ((lina G).E r.1 i.1 x) ((maxLab G).E r.2 i.2 y)
    ((lina G).E s.1 x j.1) ((maxLab G).E s.2 y j.2)
  simp only [a,← mul_sum,← sum_mul]
  simp only [lina,maxLab,h,Prod.ext_iff]
  split_ifs <;> first | tauto | simp
end Frontier

end ClockNetwork.Intervene.Visibility
