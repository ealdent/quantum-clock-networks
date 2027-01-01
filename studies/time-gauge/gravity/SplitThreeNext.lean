import SplitThreeJet

/-! # The next coefficient in a translated symbol -/

noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

/-- A polynomial of degree at most m+1 with coefficients a, b in degrees m+1 and m. -/
def Next (f : ℝ → ℝ) (m : ℕ) (a b : ℝ) :=
  Lead (fun t => f t - a * t^(m+1)) m b

namespace Next
variable {f g : ℝ → ℝ} {m k : ℕ} {a b c d : ℝ}

theorem affine (a b : ℝ) : Next (fun t => b + t*a) 0 a b := by
  unfold Next
  convert Lead.const b using 1
  funext t
  ring

theorem add (h : Next f m a b) (k : Next g m c d) :
    Next (fun t => f t + g t) m (a+c) (b+d) := by
  unfold Next at *
  convert h.add k using 1
  funext t
  ring

theorem sub (h : Next f m a b) (k : Next g m c d) :
    Next (fun t => f t - g t) m (a-c) (b-d) := by
  unfold Next at *
  convert h.sub k using 1
  funext t
  ring

theorem scale (z : ℝ) (h : Next f m a b) :
    Next (fun t => z * f t) m (z*a) (z*b) := by
  unfold Next at *
  convert h.scale z using 1
  funext t
  ring

theorem right (h : Next f m a b) (z : ℝ) :
    Next (fun t => f t * z) m (a*z) (b*z) := by
  simpa only [mul_comm z] using h.scale z

private theorem power (z : ℝ) (m : ℕ) : Lead (fun t => z*t^m) m z := by
  induction m with
  | zero => simpa using Lead.const z
  | succ m ih => simpa only [pow_succ,mul_one,mul_assoc] using ih.mul Lead.time

theorem mul (h : Next f m a b) (u : Next g k c d) :
    Next (fun t => f t * g t) (m+k+1) (a*c) (a*d+b*c) := by
  unfold Next at *
  have e := (power a (m+1)).mul u
  rw [show m+1+k = m+k+1 by omega] at e
  have p := (e.add (h.mul (power c (k+1)))).add ((h.mul u).higher
    (show m+k < m+k+1 by omega))
  rw [add_zero] at p
  convert p using 1
  funext t
  simp only [pow_add,pow_one]
  ring

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ι → ℝ}
    (h : ∀ i ∈ s, Next (f i) m (a i) (b i)) :
    Next (fun t => ∑ i ∈ s, f i t) m (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  unfold Next at *
  simpa only [Finset.sum_sub_distrib,Finset.sum_mul] using Lead.sum s h

theorem down (h : Next f (m+1) a b) (e : ∀ t, HasDerivAt f (g t) t) :
    Next g m (a * ((m:ℝ)+2)) (b * ((m:ℝ)+1)) := by
  unfold Next at *
  apply h.down
  intro t
  have q := (e t).sub ((hasDerivAt_pow (m+1+1) t).const_mul a)
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at q
  convert q using 1
  ring

end Next

theorem next_evaluated {m : ℕ} {P : Chart n Slot} {x : Raw n} {a b : ℝ}
    (h : Next (fun s => P.eval (line x (diagStep n) s)) m a b) :
    ((traced (diagStep n))^[m] P).eval x = (m.factorial:ℝ) * b := by
  induction m generalizing P a b with
  | zero =>
    have e : line x (diagStep n) 0 = x := by funext u; simp [line]
    simpa [e] using (show Lead _ 0 b from h).unique_zero 0
  | succ m ih =>
    rw [Function.iterate_succ_apply,ih (h.down (at_line x (diagStep n) P)),Nat.factorial_succ]
    push_cast
    ring

theorem next_jet {r : ℕ} {P : Chart n Slot} {x : Raw n} {a b : ℝ}
    (h : Next (fun t => P.eval (line x (diagStep n) t)) r a b) :
    (jetBlock r P).eval x = b := by
  rw [jetBlock,Block.eval_scale,next_evaluated h,inv_mul_cancel_left₀]
  exact_mod_cast Nat.factorial_ne_zero r

#print axioms Next
#print axioms Next.affine
#print axioms Next.add
#print axioms Next.sub
#print axioms Next.scale
#print axioms Next.right
#print axioms Next.mul
#print axioms Next.sum
#print axioms Next.down
#print axioms next_evaluated
#print axioms next_jet

end ADM.Split.Three
