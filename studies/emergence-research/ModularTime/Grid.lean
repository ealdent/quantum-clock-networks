import ModularTime.Blocks

/-! Within one eigenspace of the n-step evolution. The square roots of
the marginal eigenvalues are sorted within each one-step phase block
and padded with zeros. Gain is n times the uniform success probability,
or the contribution to that quantity if the sector has mass below one. -/
namespace ModularTime
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [LinearOrder I]

def gain (a : J → I → ℝ) (X Y : Block J I) : ℝ :=
  ∑ r, ∑ s, ∑ i, ∑ j, a r i * a s j * (X (r,i) (s,j) * Y (s,j) (r,i)).re

def aligned (a : J → I → ℝ) : ℝ := ∑ i, (∑ r, a r i) ^ 2

omit [LinearOrder I] in
theorem aligned_expand (a : J → I → ℝ) :
    aligned a = ∑ r, ∑ s, ∑ i, a r i * a s i := by
  unfold aligned
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_comm

theorem upper {X Y : Block J I} (a : J → I → ℝ)
    (nonneg : ∀ r i, 0 ≤ a r i) (ordered : ∀ r, Antitone (a r))
    (x : Seed X) (y : Seed Y) : gain a X Y ≤ aligned a := by
  rw [aligned_expand]
  unfold gain
  refine sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
  let w (i j : I) := ‖X (r,i) (s,j)‖ * ‖Y (s,j) (r,i)‖
  refine le_trans ?_ (pairing (a r) (a s) w (ordered r) (ordered s)
    (nonneg r) (nonneg s) (fun i j => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun i => x.weights y (r,i) s) ?_)
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (nonneg r i) (nonneg s j))
    simpa only [norm_mul, w] using Complex.re_le_norm (X (r,i) (s,j) * Y (s,j) (r,i))
  · intro j
    simpa only [w, mul_comm] using y.weights x (s,j) r

def matchRank (J I : Type*) [DecidableEq I] : Block J I :=
  (1 : Matrix I I ℂ).submatrix Prod.snd Prod.snd

theorem feasible : Seed (matchRank J I) :=
  ⟨(PosSemidef.one (n := I) (R := ℂ)).submatrix Prod.snd, fun _ _ _ => one_apply⟩

theorem attain (a : J → I → ℝ) :
    gain a (matchRank J I) (matchRank J I) = aligned a := by
  rw [aligned_expand]
  unfold gain
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · simp [matchRank]
  · intro j _ hij
    simp [matchRank, one_apply, hij]
  · simp

theorem optimum (a : J → I → ℝ) (nonneg : ∀ r i, 0 ≤ a r i)
    (ordered : ∀ r, Antitone (a r)) :
    IsGreatest {z : ℝ | ∃ X Y : Block J I, Seed X ∧ Seed Y ∧ gain a X Y = z} (aligned a) := by
  refine ⟨⟨_, _, feasible, feasible, attain a⟩, ?_⟩
  rintro _ ⟨_, _, x, y, rfl⟩
  exact upper a nonneg ordered x y

end
end ModularTime
