import Formal.ClockWindowCertMultiply

/-!
One estimate covers every multiplication tree on the sparse time
grid, including repeated squaring. A separate recurrence covers
the 1024 successive cell origins used by the lower certificate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

variable {x y u v t ε δ s : ℝ} {z w a b : ℂ}

inductive Power (ε : ℝ) (b : ℂ) : ℕ → ℂ → Prop
  | start : Power ε b 1 b
  | join {i j : ℕ} {p q z : ℂ} : Power ε b i p → Power ε b j q →
      ‖z-p*q‖ ≤ 3/2*ε → Power ε b (i+j) z

theorem Power.error {n N : ℕ} (c : Power ε b n z) (e : 0 ≤ ε)
    (q : ‖b-cis x‖ ≤ 8*ε) (d : 4*(10*N*ε)^2 ≤ ε) (g : n ≤ N) :
    ‖z-cis (n*x)‖ ≤ 10*n*ε-2*ε := by
  induction c with
  | start =>
    rw [Nat.cast_one,one_mul]
    linarith
  | @join i j p w z _ _ k l r =>
    have a : (i:ℝ) ≤ N := by exact_mod_cast (show i ≤ N by omega)
    have v : (j:ℝ) ≤ N := by exact_mod_cast (show j ≤ N by omega)
    have u : 4*(10*i*ε)*(10*j*ε) ≤ ε := by
      refine le_trans ?_ d
      rw [pow_two,← mul_assoc 4 (10*N*ε)]
      gcongr
    rw [Nat.cast_add,add_mul]
    have y := binary_error e (l (by omega)) (r (by omega)) u k
    linarith

theorem successive (r : ℕ → ℂ) (w : r 0 = 1) (e : 0 ≤ ε)
    (q : ‖b-cis x‖ ≤ 8*ε) {N : ℕ} (d : 18*N*ε ≤ 1)
    (g : ∀ n < N, ‖r (n+1)-r n*b‖ ≤ 3/2*ε) (n : ℕ) (l : n ≤ N) :
    ‖r n-cis (n*x)‖ ≤ 18*n*ε := by
  induction n with
  | zero => simp [w,cis]
  | succ n ih =>
    have a : n < N := l
    have j : 18*n*ε ≤ 1 := le_trans (by gcongr) d
    have v := linear_error e (ih a.le) j q (g n a)
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith

end ClockNetwork.WindowCert
