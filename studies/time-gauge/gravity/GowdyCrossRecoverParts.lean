import GowdyCrossRecoverLaw

/-! # Characteristic sums, differences and compatibility equations

The A pair is closed. The B pair acquires precisely the two products
removed by multiplication by exp(log T − φ). -/

noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter MeasureTheory Real Set
open scoped Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {s t : ℝ} {d e : Cauchy.Data} {u : Bundle} {φ ψ : Field}

def timePart (u : Bundle) (j : Bool) : Field := fun p =>
  (u (true,j) p + u (false,j) p)/2

def spacePart (u : Bundle) (j : Bool) : Field := fun p =>
  (u (true,j) p - u (false,j) p)/2

theorem parts_eq (u : Bundle) (b j : Bool) (p : ℝ × ℝ) :
    timePart u j p - speed b * spacePart u j p = u (b,j) p := by
  cases b <;> simp [timePart,spacePart,speed] <;> ring

theorem timePart_smooth (hu : ∀ i, Smooth1 (u i)) (j : Bool) :
    Smooth1 (timePart u j) :=
  fun p hp => ((hu (true,j) p hp).add (hu (false,j) p hp)).div_const 2

theorem spacePart_smooth (hu : ∀ i, Smooth1 (u i)) (j : Bool) :
    Smooth1 (spacePart u j) :=
  fun p hp => ((hu (true,j) p hp).sub (hu (false,j) p hp)).div_const 2

theorem timePart_periodic (hv : Global u) (j : Bool) : Periodic (timePart u j) := by
  intro t ht x
  simp only [timePart,hv.circle (true,j) t ht x,hv.circle (false,j) t ht x]

private theorem part_difference (hu : ∀ i, Smooth1 (u i)) (h : Transport u) (j : Bool)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    dt (spacePart u j) p - dx (timePart u j) p =
      (force p.1 (value u p.1 p.2) (true,j) - force p.1 (value u p.1 p.2) (false,j))/2 := by
  have ht : dt (spacePart u j) p = (dt (u (true,j)) p - dt (u (false,j)) p)/2 :=
    ((((hu (true,j)).t p hp).sub ((hu (false,j)).t p hp)).div_const 2).deriv
  have hx : dx (timePart u j) p = (dx (u (true,j)) p + dx (u (false,j)) p)/2 :=
    ((((hu (true,j)).x p hp).add ((hu (false,j)).x p hp)).div_const 2).deriv
  rw [ht,hx,← h (true,j) p hp,← h (false,j) p hp]
  simp [speed]
  ring

theorem part_closed (hu : ∀ i, Smooth1 (u i)) (h : Transport u)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    dt (spacePart u true) p = dx (timePart u true) p := by
  apply sub_eq_zero.mp
  rw [part_difference hu h true p hp]
  simp [force]
  ring

theorem part_weighted (hu : ∀ i, Smooth1 (u i)) (h : Transport u)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    dt (spacePart u false) p = dx (timePart u false) p +
      timePart u true p * spacePart u false p - spacePart u true p * timePart u false p := by
  have he := part_difference hu h false p hp
  simp [force,value] at he
  unfold timePart spacePart at he ⊢
  linear_combination he

theorem start_parts (hi : Starts u s (initial s d e)) (x : ℝ) :
    timePart u true (s,x) = d.p x / s - 1/s ∧
    spacePart u true (s,x) = deriv d.g x ∧
    timePart u false (s,x) = exp (d.g x - log s) * (e.p x / s) ∧
    spacePart u false (s,x) = exp (d.g x - log s) * deriv e.g x := by
  unfold Starts at hi
  refine ⟨?_,?_,?_,?_⟩ <;> simp [timePart,spacePart,hi,initial,speed] <;> ring

#print axioms timePart
#print axioms spacePart
#print axioms parts_eq
#print axioms timePart_smooth
#print axioms spacePart_smooth
#print axioms timePart_periodic
#print axioms part_closed
#print axioms part_weighted
#print axioms start_parts

end ADM.Gowdy.Cross.Char
