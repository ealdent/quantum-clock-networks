import GowdySingleDisturbance

/-! # Exact comparison statistics of one outcome string

The product identities here concern only the scalar model. The actual
quantum string, which can be correlated, is controlled by shots_bound.
-/
noncomputable section
namespace ADM.Gowdy.Single
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance] InnerProductSpace.complexToReal
variable {A J : Type} [Fintype A] [Fintype J]

open scoped Classical

def hit (i j : A) : ℝ := if j = i then 1 else 0

def count (i : A) : ∀ n : ℕ, Tape A n → ℝ
  | 0, _ => 0
  | n+1, t => hit i (t 0) + count i n (Fin.tail t)

def noise (p : Model A) (i : A) (n : ℕ) (t : Tape A n) :=
  count i n t - n * p.chance i

def fluct (p : Model A) (i j : A) := hit i j - p.chance i

theorem noise_cons (p : Model A) (i : A) (n : ℕ) (j : A) (t : Tape A n) :
    noise p i (n+1) (cons j t) = fluct p i j + noise p i n t := by
  simp only [noise,count,cons,Fin.tail_cons,Fin.cons_zero,fluct,Nat.cast_succ]
  ring

theorem fluct_mean (p : Model A) (i : A) : ∑ j, p.chance j * fluct p i j = 0 := by
  simp [fluct,hit,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,p.sum_chance]

theorem fluct_sq (p : Model A) (i : A) :
    ∑ j, p.chance j * fluct p i j ^ 2 = p.chance i - p.chance i ^ 2 := by
  have h (j : A) : p.chance j * fluct p i j ^ 2 =
      (if j = i then p.chance i - 2 * p.chance i ^ 2 else 0) +
      p.chance j * p.chance i ^ 2 := by
    by_cases e : j = i <;> simp [fluct,hit,e]
    ring
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Finset.sum_mul,p.sum_chance]
  ring

theorem noise_mean (p : Model A) (i : A) (n : ℕ) :
    ∑ t, (iid p n).chance t * noise p i n t = 0 := by
  induction n with
  | zero => simp [noise,count]
  | succ n ih =>
    rw [sum_tape n,← fluct_mean p i]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [iid_cons,noise_cons,mul_add,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
      ← Finset.sum_mul,Model.sum_chance,ih,one_mul,mul_zero,add_zero]

theorem noise_square (p : Model A) (i : A) (n : ℕ) :
    ∑ t, (iid p n).chance t * noise p i n t ^ 2 = n * (p.chance i - p.chance i ^ 2) := by
  induction n with
  | zero => simp [noise,count]
  | succ n ih =>
    have h (j : A) :
        ∑ t, (iid p (n+1)).chance (cons j t) * noise p i (n+1) (cons j t) ^ 2 =
          p.chance j * fluct p i j ^ 2 +
          p.chance j * (n * (p.chance i - p.chance i ^ 2)) := by
      have hh (t : Tape A n) :
          (iid p (n+1)).chance (cons j t) * noise p i (n+1) (cons j t) ^ 2 =
            p.chance j * fluct p i j ^ 2 * (iid p n).chance t +
            (2*p.chance j*fluct p i j) * ((iid p n).chance t * noise p i n t) +
            p.chance j * ((iid p n).chance t * noise p i n t ^ 2) := by
        rw [iid_cons,noise_cons]
        ring
      simp only [hh,Finset.sum_add_distrib,←Finset.mul_sum,Model.sum_chance,noise_mean,
        ih,mul_one,mul_zero,add_zero]
    rw [sum_tape n]
    simp only [h,Finset.sum_add_distrib,←Finset.sum_mul,fluct_sq,p.sum_chance,Nat.cast_succ]
    ring

def empirical (n : ℕ) (t : Tape A n) (i : A) := count i n t / n

def discrepancy (x y : A → ℝ) : ℝ := ∑ i, (x i - y i)^2

theorem discrepancy_nonneg (x y : A → ℝ) : 0 ≤ discrepancy x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem discrepancy_eq {x y : A → ℝ} (h : discrepancy x y = 0) : x = y := by
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j - y j))).mp h i
      (Finset.mem_univ _)))

theorem discrepancy_triangle (x y z : A → ℝ) :
    discrepancy y z ≤ 2 * (discrepancy x y + discrepancy x z) := by
  simp only [discrepancy,←Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (2*x i-y i-z i)]

theorem ideal_risk (p : Model A) {n : ℕ} (hn : 0 < n) :
    ∑ t, (iid p n).chance t * discrepancy (empirical n t) p.chance ≤ 1/n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he (t : Tape A n) (i : A) :
      (iid p n).chance t * (empirical n t i - p.chance i)^2 =
      ((iid p n).chance t * noise p i n t ^ 2) / (n:ℝ)^2 := by
    unfold empirical noise
    field_simp
  simp only [discrepancy,Finset.mul_sum,he]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_div,noise_square,←Finset.mul_sum,Finset.sum_sub_distrib,p.sum_chance]
  have h : 0 ≤ ∑ i, p.chance i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  field_simp
  linarith only [h]

#print axioms noise_square
#print axioms ideal_risk

end ADM.Gowdy.Single
