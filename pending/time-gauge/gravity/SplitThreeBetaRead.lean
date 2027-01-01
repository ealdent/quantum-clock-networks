import SplitThreeBetaSites

/-! # The neighbor values of beta on a one-site background -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

namespace BetaTest
variable {n : ℕ} {x : Cell n}


variable {u : Raw n} {s : Cell n}

theorem re_mul (u : Raw n) (s : Cell n) (e f : E) :
    read u s (.mul e f) = read u s e * read u s f := rfl

theorem re_add (u : Raw n) (s : Cell n) (e f : E) :
    read u s (.add e f) = read u s e + read u s f := rfl

private theorem re_sub (u : Raw n) (s : Cell n) (e f : E) :
    read u s (.sub e f) = read u s e - read u s f := rfl

private theorem re_coeff (u : Raw n) (s : Cell n) (f : R) :
    read u s (.coeff f) = sample n f s := rfl

theorem det_off (hu : Supported x u) (hs : s ≠ x) (t : ℝ) :
    read (line u (diagStep n) t) s deltaE = t^3 := by
  simp [deltaE,re_mul,re_add,re_sub,metric_off hu hs,delta]
  ring

theorem cof_off (hu : Supported x u) (hs : s ≠ x) (t : ℝ) (i j : I) :
    read (line u (diagStep n) t) s (cofE i j) = t^2 * delta i j := by
  fin_cases i <;> fin_cases j <;> simp [cofE,re_mul,re_sub,metric_off hu hs,delta,sq]

theorem beta_off (hu : Supported x u) (hs : s ≠ x) (t : ℝ) (k : I) :
    read (line u (diagStep n) t) s (betaE 1 c k) = t^14 * gradC n k s := by
  simp [betaE,re_mul,re_coeff,read_total,det_off hu hs,cof_off hu hs,delta,gradC]
  ring

theorem diff_on (hn : 20 ≤ n) (hu : Supported x u) (t : ℝ) (i k : I) :
    read (line u (diagStep n) t) x (.step (.diff i r1) (betaE 1 c k)) =
      t^14 * gridDiff n i r1 (gradC n k) x := by
  rw [read_diff,beta_off hu (arm_neq hn x i).1,beta_off hu (arm_neq hn x i).2]
  change _ = t^14 * ((2*r1.h n)⁻¹ * (gradC n k (x+rot n (arm i r1 n)) -
    gradC n k (x+rot n (-arm i r1 n))))
  ring

#print axioms re_mul
#print axioms re_add
#print axioms det_off
#print axioms cof_off
#print axioms beta_off
#print axioms diff_on
end BetaTest
end ADM.Split.Three
