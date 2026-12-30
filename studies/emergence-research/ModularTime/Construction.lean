import ModularTime.Temperature
import ModularTime.Ceiling

/-! The normalized attaining thermal spectrum has n levels. A common
shift of all log populations affects the phases by a common scalar. -/
namespace ModularTime
open Real Finset
noncomputable section
variable {n : ℕ}

def geometric (n : ℕ) (g c : ℝ) (j : Fin n) := c * teeth n (exp (-g)) j

theorem log_geometric {c : ℝ} (hc : 0 < c) (g : ℝ) (i : Fin n) :
    log (geometric n g c i) = log c - ↑i.val * g := by
  unfold geometric teeth
  rw [log_mul hc.ne' (pow_pos (exp_pos _) _).ne', log_pow, log_exp]
  ring

theorem regular_frame {g d c : ℝ} (scale : (n:ℝ)*d*g = π) (hc : 0 < c) :
    Frame (fun i => tick d (geometric n g c i)) := by
  refine ⟨fun _ => tick_unit _ _, ?_, ?_⟩
  · intro i j
    unfold tick
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨(j.val : ℤ) - i.val, ?_⟩
    rw [log_geometric hc, log_geometric hc, ← scale]
    push_cast
    ring
  · intro i j h
    unfold tick at h
    obtain ⟨k,u⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have v := congrArg Complex.im u
    simp [Complex.mul_im, Complex.mul_re, log_geometric hc] at v
    have m : (j.val:ℝ) - i.val = k * (n:ℝ) := by
      apply mul_right_cancel₀ pi_pos.ne'
      calc
        _ = (j.val-i.val:ℝ) * (n*d*g) := by rw [scale]
        _ = _ := by linarith only [congrArg (fun t : ℝ => t * n) v]
    have mi : (j.val:ℤ) - i.val = k * (n:ℤ) := by exact_mod_cast m
    have hk : k = 0 := by
      rcases lt_trichotomy k 0 with l | l | l
      · have b := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (Int.natCast_nonneg n)
        omega
      · exact l
      · have b := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg n)
        omega
    rw [hk, zero_mul] at mi
    exact Fin.ext (by omega)

def amplitude (n : ℕ) (r : ℝ) := (√(mass (teeth n r)))⁻¹

theorem amplitude_pos (hn : 0 < n) (r : ℝ) : 0 < amplitude n r :=
  inv_pos.mpr (sqrt_pos_of_pos (mass_teeth hn r))

def canonical (n : ℕ) (g : ℝ) (j : Fin n) (_ : Unit) :=
  geometric n g (amplitude n (exp (-g))) j

theorem canonical_mass (hn : 0 < n) (g : ℝ) : weight (canonical n g) = 1 := by
  let b := teeth n (exp (-g))
  have t : mass (fun j => amplitude n (exp (-g))*b j) =
      amplitude n (exp (-g))^2 * mass b := by simp only [mass, mul_pow, mul_sum]
  change (∑ _i : Unit, mass (fun j => amplitude n (exp (-g))*b j)) = _
  rw [Fintype.sum_unique, t, amplitude, inv_pow, sq_sqrt (mass_teeth hn _).le]
  exact inv_mul_cancel₀ (mass_teeth hn _).ne'

end
end ModularTime
