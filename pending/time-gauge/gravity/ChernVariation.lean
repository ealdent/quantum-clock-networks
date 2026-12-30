import ChernBase
import ADMProlongation

/-! # First variation of the fixed-frame Chern–Simons density

The pure derivative term is kept until integration on the periodic chart.
All matrix products are noncommuting tangent-space products. -/
noncomputable section
namespace ADM.Chern
namespace Variation
open Finset
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 230000

variable {A B : Type} [CommRing A] [CommRing B]
private theorem rotate (P F H : Tensor A) : tr P (act F H) = tr F (act H P) := by
  have swap (M N : Tensor A) : tr M N = tr N M := by
    simp only [tr,diag,act]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [swap, tr, act_assoc]
  rfl

private theorem add_right (P F H : Tensor A) : tr P (F+H) = tr P F + tr P H :=
  pair_add P (transpose F) (transpose H)

private theorem sub_right (P F H : Tensor A) : tr P (F-H) = tr P F - tr P H :=
  pair_sub P (transpose F) (transpose H)

variable [Algebra ℝ A] [Algebra ℝ B] {C : Chart A} {D : Chart B}
  (P : Prolong C D) {G : Connection A} {g X : Connection B}

private theorem tr_j {M N : Tensor A} {m n m' n' : Tensor B}
    (h : P.tensor M = jetT m m') (k : P.tensor N = jetT n n') :
    P.j (tr M N) = (tr m n,tr m' n + tr m n') := by
  have e : P.tensor (transpose N) = jetT (transpose n) (transpose n') :=
    funext fun i => funext fun j => congrFun (congrFun k j) i
  change P.j (pair M (transpose N)) = _
  rw [P.pair_j,h,e,jetPair_eq]
  rfl

private theorem slice_j (h : P.connection G = jetG g X) (i : I) :
    P.tensor (slice G i) = jetT (slice g i) (slice X i) :=
  funext fun j => funext fun k => congrFun (congrFun (congrFun h j) i) k

private theorem d_j (h : P.connection G = jetG g X) (j k : I) :
    P.tensor (dT C j (slice G k)) = jetT (dT D j (slice g k)) (dT D j (slice X k)) := by
  funext a b
  change P.j (C.d j (G a k b)) = _
  rw [P.diff,show P.j (G a k b) = (g a k b,X a k b) from
    congrFun (congrFun (congrFun h a) k) b]
  rfl

private theorem product_j (h : P.connection G = jetG g X) (j k : I) :
    P.tensor (act (slice G j) (slice G k)) =
      jetT (act (slice g j) (slice g k))
        (act (slice X j) (slice g k) + act (slice g j) (slice X k)) := by
  rw [P.act_j,slice_j P h,slice_j P h,actJ_eq]

def kinetic (D : Chart B) (g X : Connection B) (i j k : I) :=
  tr (slice X i) (dT D j (slice g k)) + tr (slice g i) (dT D j (slice X k))

def cubic (g X : Connection B) (i j k : I) :=
  tr (slice X i) (act (slice g j) (slice g k)) +
    (tr (slice g i) (act (slice X j) (slice g k)) +
    tr (slice g i) (act (slice g j) (slice X k)))

def rate (D : Chart B) (g X : Connection B) : B :=
  cyc fun i j k => kinetic D g X i j k - kinetic D g X i k j +
    constR B (2/3) * (cubic g X i j k - cubic g X i k j)

theorem density_j (h : P.connection G = jetG g X) :
    (P.j (density C G)).2 = rate D g X := by
  have d (i j k : I) := tr_j P (slice_j P h i) (d_j P h j k)
  have c (i j k : I) := tr_j P (slice_j P h i) (product_j P h j k)
  simp only [density,sub_right,cyc,map_add,map_sub,P.mul,P.constant,d,c,jetMul,
    Prod.snd_add,Prod.snd_sub,zero_mul,zero_add,rate,kinetic,cubic,add_right]

#print axioms density_j

open TorusSpace

theorem kinetic_avg (G Y : Connection R) (i j k : I) :
    avg (kinetic chart G Y i j k) = avg (tr (slice Y i) (dT chart j (slice G k))) -
      avg (tr (slice Y k) (dT chart j (slice G i))) := by
  have h : chart.d j (tr (slice G i) (slice Y k)) =
      tr (dT chart j (slice G i)) (slice Y k) + tr (slice G i) (dT chart j (slice Y k)) :=
    dT_pair j (slice G i) (transpose (slice Y k))
  have e := stokes j (tr (slice G i) (slice Y k))
  have swap (M N : Tensor R) : tr M N = tr N M := by
    simp only [tr,diag,act]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [h,map_add,swap (dT chart j (slice G i))] at e
  rw [kinetic,map_add]
  linear_combination e

omit [Algebra ℝ B] in
theorem cubic_eq (G Y : Connection B) (i j k : I) :
    cubic G Y i j k = tr (slice Y i) (act (slice G j) (slice G k)) +
      (tr (slice Y j) (act (slice G k) (slice G i)) +
       tr (slice Y k) (act (slice G i) (slice G j))) := by
  rw [cubic,rotate (slice G i) (slice Y j),rotate (slice G i) (slice G j),
    rotate (slice G j) (slice Y k)]

theorem average_rate (G Y : Connection R) :
    avg (rate chart G Y) = 2 * avg (response chart G Y) := by
  have c (f : R) : avg (constR R (2/3) * f) = 2/3 * avg f := average_const integral _ _
  simp only [rate,response,cyc,curvature,sub_right,add_right,map_add,map_sub,c,
    kinetic_avg,cubic_eq]
  ring

#print axioms kinetic_avg
#print axioms cubic_eq
#print axioms average_rate
end Variation
end ADM.Chern
