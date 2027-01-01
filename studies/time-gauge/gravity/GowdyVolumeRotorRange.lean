import GowdyVolumeRotorPotential

/-! # Uniform coordinate and link bounds

The expression for each link uses coordinate differences before
division by the spatial step. The summed potential then has a single
factor N in front, with no inverse amplitude mesh.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History VolumeGraph Real
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600

variable {N m : ℕ}

def extent (m : ℕ) (δ : ℝ) := |δ| * (↑(m/2) : ℝ)

def envelope (m : ℕ) (δ η b : ℝ) :=
  (exp (extent m δ) * (2 * extent m η))^2 + (exp b * (2 * extent m δ))^2

def rawWall (δ η b : ℝ) (i : ZMod N) (c : Config N m) :=
  (exp (readQ δ i c) * (readPsi η (i+1) c - readPsi η i c))^2 +
  (exp b * (readQ δ (i+1) c - readQ δ i c))^2

theorem extent_nonneg (m : ℕ) (δ : ℝ) : 0 ≤ extent m δ := by unfold extent; positivity

theorem envelope_nonneg (m : ℕ) (δ η b : ℝ) : 0 ≤ envelope m δ η b := by
  unfold envelope
  positivity

theorem rawWall_nonneg (δ η b : ℝ) (i : ZMod N) (c : Config N m) : 0 ≤ rawWall δ η b i c := by
  unfold rawWall
  positivity

theorem rawWall_scale [NeZero N] (δ η b : ℝ) (i : ZMod N) (c : Config N m) :
    (2*π*spacing N) * wall δ η b i c = N * rawWall δ η b i c := by
  have hp := pi_pos
  have hn := NeZero.pos N
  unfold wall rawWall edgePsi edgeQ spacing
  field_simp

theorem potential_raw [NeZero N] (δ η b : ℝ) (c : Config N m) :
    potential δ η b c = N * ∑ i, rawWall δ η b i c := by
  simp only [potential,Finset.mul_sum,rawWall_scale]

variable [NeZero m]

theorem coordinate_bound (δ : ℝ) (z : ZMod m) :
    |δ * (z.valMinAbs : ℝ)| ≤ extent m δ := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg δ)
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr (ZMod.natAbs_valMinAbs_le z)

theorem readQ_bound (δ : ℝ) (i : ZMod N) (c : Config N m) : |readQ δ i c| ≤ extent m δ :=
  coordinate_bound δ _

theorem readPsi_bound (η : ℝ) (i : ZMod N) (c : Config N m) : |readPsi η i c| ≤ extent m η :=
  coordinate_bound η _

private theorem edge_bound {u a v p q : ℝ} (hu : u ≤ a) (hp : |p| ≤ v) (hq : |q| ≤ v) :
    (exp u * (p-q))^2 ≤ (exp a * (2*v))^2 := by
  apply sq_le_sq.mpr
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
  exact mul_le_mul (exp_le_exp.mpr hu)
    ((abs_sub _ _).trans ((add_le_add hp hq).trans ((two_mul v).symm.le.trans
      (le_abs_self _)))) (abs_nonneg _) (exp_pos _).le

theorem rawWall_bound (δ η b : ℝ) (i : ZMod N) (c : Config N m) :
    rawWall δ η b i c ≤ envelope m δ η b :=
  add_le_add (edge_bound ((le_abs_self _).trans (readQ_bound δ i c))
    (readPsi_bound η (i+1) c) (readPsi_bound η i c))
    (edge_bound le_rfl (readQ_bound δ (i+1) c) (readQ_bound δ i c))


#print axioms extent
#print axioms envelope
#print axioms rawWall
#print axioms extent_nonneg
#print axioms envelope_nonneg
#print axioms rawWall_nonneg
#print axioms rawWall_scale
#print axioms potential_raw
#print axioms coordinate_bound
#print axioms readQ_bound
#print axioms readPsi_bound
#print axioms rawWall_bound
end ADM.Gowdy.VolumeRotor
