import ModularTime.Phases
import ModularTime.Ladder

/-! If the one-step phases are p^(i Δ), every two different ones in a
common n-step class require at least 2π/(n Δ) of log-probability gap.
The arguments take amplitudes, so p = a². -/
namespace ModularTime
open Real
noncomputable section

def tick (d a : ℝ) := Complex.exp (↑(2 * d * log a) * Complex.I)

theorem tick_unit (d a : ℝ) : ‖tick d a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem quantized {a b d : ℝ} {n : ℕ} (h : tick d a ^ n = tick d b ^ n) :
    ∃ k : ℤ, (n:ℝ) * d * (log a - log b) = k * π := by
  unfold tick at h
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at h
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, ?_⟩
  have m := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.mul_re] at m
  linarith

theorem modular_gap {a b d g : ℝ} {n : ℕ}
    (hnd : 0 < (n:ℝ)*d) (scale : (n:ℝ)*d*g = π)
    (ha : 0 < a) (hb : 0 < b) (order : b ≤ a)
    (h : tick d a ^ n = tick d b ^ n) (ne : tick d a ≠ tick d b) :
    b ≤ a * exp (-g) := by
  have lt : b < a := order.lt_of_ne (fun e => ne (by rw [e]))
  obtain ⟨k,hk⟩ := quantized h
  have pk : 0 < (k:ℝ) * π := hk ▸ mul_pos hnd (sub_pos.mpr (log_lt_log hb lt))
  have pk' : 0 < k := by exact_mod_cast (pos_of_mul_pos_left pk pi_pos.le)
  have u : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
  have gl : g ≤ log a - log b :=
    le_of_mul_le_mul_left (by rw [scale, hk]; nlinarith [pi_pos]) hnd
  calc
    b = exp (log b) := (exp_log hb).symm
    _ ≤ exp (log a + -g) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_add, exp_log ha]

variable {n : ℕ}
def Thermal (z : Fin n → ℂ) (d : ℝ) (a : Fin n → ℝ) : Prop :=
  ∀ j, 0 < a j → tick d (a j) = z j

theorem one_gap {z : Fin n → ℂ} (f : Frame z) {d g : ℝ}
    (hnd : 0 < (n:ℝ)*d) (scale : (n:ℝ)*d*g = π)
    {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (ht : Thermal z d a)
    {u v : Fin n} (ne : u ≠ v) (o : a v ≤ a u) :
    a v ≤ a u * exp (-g) := by
  rcases (ha v).eq_or_lt with h | p
  · exact h.symm.le.trans (mul_nonneg (ha u) (exp_pos _).le)
  have q := p.trans_le o
  apply modular_gap hnd scale q p o
  · rw [ht u q, ht v p, f.period u v]
  · rw [ht u q, ht v p]
    exact fun e => ne (f.distinct e)

theorem sorted_spacing {z : Fin n → ℂ} (f : Frame z) {d g : ℝ}
    (hnd : 0 < (n:ℝ)*d) (scale : (n:ℝ)*d*g = π)
    {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (ht : Thermal z d a) :
    ∃ e, Spaced a (exp (-g)) e := by
  let e := Tuple.sort (fun j => -a j)
  have h : Antitone (a ∘ e) := by
    intro i j ij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -a k) ij)
  refine ⟨e, ?_⟩
  intro i j hij
  have all : ∀ m, i.val ≤ m → ∀ hm : m < n, a (e ⟨m,hm⟩) ≤ a (e i)*exp (-g)^(m-i.val) := by
    intro m u
    induction m, u using Nat.le_induction with
    | base => intro hm; simp
    | succ k le ih =>
      intro hk
      let p : Fin n := ⟨k, by omega⟩
      let q : Fin n := ⟨k+1,hk⟩
      have lt : p < q := Nat.lt_succ_self k
      have w := one_gap f hnd scale ha ht (e.injective.ne lt.ne) (h lt.le)
      have z' := w.trans (mul_le_mul_of_nonneg_right (ih p.isLt) (exp_pos _).le)
      rw [show k+1-i.val = k-i.val+1 by omega, pow_succ, ← mul_assoc]
      exact z'
  exact all j.val hij j.isLt

end
end ModularTime
