import SplitTransportBase

/-! The adjoint and symmetric projection give the two coordinate gradients. -/
noncomputable section
namespace ADM.Split.Transport
open SplitLimit TorusSpace Finset SplitADM Repeat
open Three (metricAt)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

variable {L B : Stencil n}

private theorem project_pair (u v : Tensor ℝ) (hv : Sym v) :
    (∑ i, ∑ j, (1/2 : ℝ) * (u i j + u j i) * v i j) =
      ∑ a : Slot, u a.1 a.2 * v a.1 a.2 := by
  rw [Fintype.sum_prod_type]
  have hs : (∑ i, ∑ j, u j i * v i j) = ∑ i, ∑ j, u i j * v i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hv j i]
  simp only [mul_assoc, add_mul, ← Finset.mul_sum, sum_add_distrib, hs]
  ring

theorem generator_momentum (L : Stencil n) (z : Raw n) :
    generator L z =
      mean n (fun x => ∑ a : Slot, z (x,a,true) * L (fun y => metricAt z y a.1 a.2) x) := by
  apply congrArg (mean n)
  funext x
  apply project_pair (fun i j => z (x,(i,j),true))
    (fun i j => L (fun y => metricAt z y i j) x)
  intro i j
  have hs : (fun y => metricAt z y i j) = (fun y => metricAt z y j i) := by
    funext y
    rw [metricAt, metricAt, add_comm]
  exact congrArg (fun f => L f x) hs

theorem generator_adjoint (hB : ∀ f g, mean n (f * L g) = mean n (B f * g)) (z : Raw n) :
    generator L z =
      mean n (fun x => ∑ a : Slot, z (x,a,false) * B (fun y => momentumAt z y a.1 a.2) x) := by
  have hs : generator L z =
      ∑ i, ∑ j, mean n ((fun y => momentumAt z y i j) * L (fun y => metricAt z y i j)) := by
    simp only [generator, ← map_sum]
    apply congrArg (mean n)
    funext x
    simp only [Finset.sum_apply, Pi.mul_apply]
  simp only [hs, hB, ← map_sum]
  apply congrArg (mean n)
  funext x
  simp only [Finset.sum_apply, Pi.mul_apply]
  rw [show (∑ i, ∑ j, B (fun y => momentumAt z y i j) x * metricAt z x i j) =
      ∑ i, ∑ j, metricAt z x i j * B (fun y => momentumAt z y i j) x by
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _]
  apply project_pair (fun i j => z (x,(i,j),false))
    (fun i j => B (fun y => momentumAt z y i j) x)
  intro i j
  have ht : (fun y => momentumAt z y i j) = (fun y => momentumAt z y j i) := by
    funext y
    rw [momentumAt, momentumAt, add_comm]
  exact congrArg (fun f => B f x) ht

private theorem entry (G : Raw n → ℝ) (b : Bool) (V : Raw n → Cell n → Slot → ℝ)
    (he : ∀ z, G z = mean n (fun x => ∑ a : Slot, z (x,a,b) * V z x a))
    (hV : ∀ y z : Raw n, (∀ x a, y (x,a,!b) = z (x,a,!b)) → V y = V z)
    (z : Raw n) (s : Cell n) (a : Slot) :
    count n * coord G (s,a,b) z = V z s a := by
  have hl (t : ℝ) : G (fun c => z c + t * (if c = (s,a,b) then 1 else 0)) =
      G z + t * ((count n)⁻¹ * V z s a) := by
    let y : Raw n := fun c => z c + t * (if c = (s,a,b) then 1 else 0)
    have hy : V y = V z := hV y z fun x u => by simp [y]
    have hsum (x : Cell n) :
        (∑ u : Slot, y (x,u,b) * V z x u) =
          (∑ u : Slot, z (x,u,b) * V z x u) + (if x = s then t * V z s a else 0) := by
      by_cases hx : x = s <;> simp [y, hx, add_mul, sum_add_distrib]
    rw [he y, he z, hy]
    simp only [mean_eq, hsum, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  have hd : HasDerivAt (fun t : ℝ => G (fun c => z c + t * (if c = (s,a,b) then 1 else 0)))
      ((count n)⁻¹ * V z s a) 0 := by
    simp only [hl]
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const ((count n)⁻¹ * V z s a)).const_add (G z))
  rw [coord, hd.deriv, mul_inv_cancel_left₀ (count_pos n).ne']

theorem coord_metric (hB : ∀ f g, mean n (f * L g) = mean n (B f * g))
    (z : Raw n) (s : Cell n) (a : Slot) :
    count n * coord (generator L) (s,a,false) z = B (fun y => momentumAt z y a.1 a.2) s := by
  refine entry (generator L) false
    (fun u x b => B (fun y => momentumAt u y b.1 b.2) x)
    (generator_adjoint hB) ?_ z s a
  intro y w h
  have hs : ∀ x a, y (x,a,true) = w (x,a,true) := h
  simp only [momentumAt, hs]

theorem coord_momentum (L : Stencil n) (z : Raw n) (s : Cell n) (a : Slot) :
    count n * coord (generator L) (s,a,true) z = L (fun y => metricAt z y a.1 a.2) s := by
  refine entry (generator L) true
    (fun u x b => L (fun y => metricAt u y b.1 b.2) x)
    (generator_momentum L) ?_ z s a
  intro y w h
  have hs : ∀ x a, y (x,a,false) = w (x,a,false) := h
  simp only [metricAt, hs]

#print axioms generator_momentum
#print axioms generator_adjoint
#print axioms coord_metric
#print axioms coord_momentum
end ADM.Split.Transport
