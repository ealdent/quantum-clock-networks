import HJScaleWave
import HJTensorTest

/-! # The wave test at every finite spatial size

Divide by the constant leading phase at the new reference geometry.
No field-dependent factor is removed in taking the derivatives.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Gradient Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

def relative (c s : ℝ) (n : ℕ) (z : Q) :=
  state c n (rescale s z) / factor c (rescale s background)

theorem relative_eq (c s : ℝ) (n : ℕ) :
    relative c s n = fun z => (Real.exp (2*s):ℂ)^n * state (moveBranch c s) n z := by
  funext z
  rw [relative, state_scaled, mul_div_cancel_left₀ _ (factor_ne _ _)]

theorem moved_ne {c : ℝ} (hc : c ≠ 0) (s : ℝ) : moveBranch c s ≠ 0 :=
  mul_ne_zero hc (Real.exp_pos _).ne'

theorem second_scaled (s : ℝ) {c : ℝ} (hc : c ≠ 0) {k : ℕ} (m : Mode k)
    (w : Fields J) (n : ℕ) :
    secondAt (relative c s (n+1)) m.v w =
      (Real.exp (2*s):ℂ)^(n+1) * secondAt (state (moveBranch c s) (n+1)) m.v w := by
  have hm := m.all_tests (moveBranch c s) (moved_ne hc s) w (n+1)
  have hp := factor_jet (moveBranch c s) hm
  rw [relative_eq, show secondAt (state (moveBranch c s) (n+1)) m.v w = _
    from hp.second_value]
  exact (hp.scale _).second_value

theorem moved_ratio (c s : ℝ) (k : ℕ) :
    Real.exp (2*s) * ratio (moveBranch c s) k = Real.exp (-s) * ratio c k := by
  simp only [ratio, moveBranch, mul_pow, div_eq_mul_inv, mul_inv_rev, ← Real.exp_nat_mul,
    ← Real.exp_neg]
  have e : Real.exp (2*s) * Real.exp (-((↑(2:ℕ):ℝ) * (3/2*s))) = Real.exp (-s) := by
    rw [← Real.exp_add]
    norm_num
    ring_nf
  rw [← e]
  ring

theorem any_size (c : ℝ) (hc : c ≠ 0) (s : ℝ) :
    ∃ l : ℕ, 0 < l ∧ ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
      ¬ Summable (fun n : ℕ =>
        secondAt (relative c s (n+1)) (polarizedMode l x y) (polarizedMode l x y)) := by
  obtain ⟨l,hl,ht⟩ := physical_modes _ (moved_ne hc s) _ (Real.exp_pos (2*s)).ne'
  refine ⟨l,hl,fun x y hxy hs => (ht x y hxy).2 ?_⟩
  exact hs.congr fun n => second_scaled s hc (gravitational l hl x y hxy) _ n

theorem finite_sum (c : ℝ) (hc : c ≠ 0) (s : ℝ) (k : ℕ) (hk : 0 < k)
    (a b : ℝ) (hab : a^2 + b^2 = 1)
    (z : ℝ) (hz : z^2 = Real.exp (-s) * ratio c k) (hl : |z| < 1) :
    HasSum (fun n : ℕ => secondAt (relative c s (n+1))
        (polarizedMode k a b) (polarizedMode k a b))
      (Complex.I * ((c * Real.exp (3/2*s) / 8 *
        (z^2 * Real.cos z / (Real.cos z + z * Real.sin z)) : ℝ):ℂ)) := by
  have h : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hn
    rw [hn.1, hn.2] at hab
    norm_num at hab
  rw [← moved_ratio] at hz
  have t := gravity_low _ (moved_ne hc s) k hk a b h _ z hz hl
  rw [hab, moveBranch, mul_assoc, ← Complex.ofReal_mul, show
    1/2 * (c * Real.exp (3/2*s)/4 * (z^2*Real.cos z/(Real.cos z+z*Real.sin z))) =
      c * Real.exp (3/2*s)/8 * (z^2*Real.cos z/(Real.cos z+z*Real.sin z)) by ring] at t
  exact t.congr_fun fun n => second_scaled s hc (gravitational k hk a b h) _ n

#print axioms relative_eq
#print axioms second_scaled
#print axioms moved_ratio
#print axioms any_size
#print axioms finite_sum
end ADM.Quantum.HJ
