import SplitADMCyclic

/-!
The densitized vacuum ADM brackets for the periodic stencil sequence.
Pair limits, an independent comparison at triple depth and the cyclic
three-normal identity all refer to the classical Poisson bracket.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem gen_normal_zero (x : Data) (a b c : R) (h : a+b+c = 0) :
    gen (normal a) x + gen (normal b) x + gen (normal c) x = 0 := by
  simp only [gen, val_normal, ← map_add, ← add_mul, h, zero_mul, map_zero]

private theorem gen_shift_add (x : Data) (X Y : Vec R) :
    gen (shift (X+Y)) x = gen (shift X) x + gen (shift Y) x := by
  have e : lie chart (X+Y) (metric x) =
      lie chart X (metric x) + lie chart Y (metric x) := by
    funext i j
    simp only [lie, Pi.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib]
    abel
  rw [gen, gen, gen, val_shift, val_shift, val_shift, e, pair_add, map_add]

private theorem gen_shift_zero (x : Data) (X Y Z : Vec R) (h : X+Y+Z = 0) :
    gen (shift X) x + gen (shift Y) x + gen (shift Z) x = 0 := by
  rw [← gen_shift_add, ← gen_shift_add, h, gen, val_shift]
  have e : lie chart 0 (metric x) = 0 := by
    funext i j
    simp [lie]
  rw [e, pair_zero, map_zero]

/-- The cyclic sum of the three-normal brackets vanishes on all smooth
inputs, including those with degenerate or indefinite projected tensors. -/
theorem jacobi (x : Data) (f m u : R) :
    (three f m u).continuum x + (three m u f).continuum x + (three u f m).continuum x = 0 := by
  rw [CCC, CCC, CCC]
  linarith [gen_normal_zero x _ _ _ (lapse_cycle x f m u),
    gen_shift_zero x _ _ _ (betaAlong_cycle x f m u)]

/-- The corresponding cyclic comparison also holds for independently
regulated field-dependent shifts in the limit. -/
theorem cyclic_limit (x : Data) (f m u : R) :
    Tendsto (fun n =>
      poisson ((betaShift f m).grid n) ((normal u).grid n) (restrict n x) +
      poisson ((betaShift m u).grid n) ((normal f).grid n) (restrict n x) +
      poisson ((betaShift u f).grid n) ((normal m).grid n) (restrict n x))
      atTop (𝓝 0) := by
  have h := jacobi x f m u
  unfold three at h
  rw [CC_inside, CC_inside, CC_inside] at h
  rw [← h]
  exact (((Tree.fork (B f m) (C u)).limit x).add ((Tree.fork (B m u) (C f)).limit x)).add
    ((Tree.fork (B u f) (C m)).limit x)

#print axioms jacobi
#print axioms cyclic_limit
#print axioms potential_track
#print axioms density_derivative
#print axioms CC
#print axioms DC
#print axioms DD
#print axioms adm_limit
#print axioms CC_inside_limit
#print axioms CCC_limit
#print axioms CCD
#print axioms Probe.test_limits
#print axioms Probe.correction

end ADM.SplitADM
