import SplitKinExitParity

/-! # Exact complex kinetic response of both traceless directions -/
noncomputable section
namespace ADM.Split.FlatPair.Kin
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped ComplexConjugate
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


variable (x : Cell n) (a : Vec ℝ) (d : ℝ)

private def gainAt (n : ℕ) (d : ℝ) (p : Bool) := d * (if p then -count n else count n)

private theorem step (p : Bool) (P : Chart n Slot) :
    Repeat.act (mode x a p) (P.wick (Semi.displaced (Fock n) (diagStep n) d)) =
      (gainAt n d p : ℂ) •
        (traced (axis x a (!p)) P).wick (Semi.displaced (Fock n) (diagStep n) d) := by
  have h : Varies (Semi.displaced (Fock n) (diagStep n) d) (mode x a p)
      (fun y => gainAt n d p * axis x a (!p) y) := by
    intro y
    rw [Semi.displaced_φ, map_add, map_smul, act_right, smul_zero, zero_add, map_smul,
      varies x a p y, smul_smul]
    simp only [gainAt, mul_assoc, Complex.ofReal_mul]
  rw [h.wick, wick_linear]

private theorem twice (p q : Bool) (P : Chart n Slot) :
    vacuum (Repeat.act (mode x a p) (Repeat.act (mode x a q)
      (P.wick (Semi.displaced (Fock n) (diagStep n) d)))) =
        ((gainAt n d q * (gainAt n d p *
          (traced (axis x a (!p)) (traced (axis x a (!q)) P)).eval (diagStep n)) : ℝ) : ℂ) := by
  rw [step, map_smul, step, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    vac_displaced, Complex.ofReal_mul, Complex.ofReal_mul]

theorem square_exact (ha : ∑ i, a i = 0) :
    Grid.gram (square x a 1) (value n d kinetic) =
      ((-(d^2 * count n * pair a a) / 2 : ℝ) : ℂ) := by
  have h := ward x a ((grid n kinetic).wick (Semi.displaced (Fock n) (diagStep n) d))
  simp only [diff_eq, map_add, map_smul, smul_eq_mul, twice, Bool.not_true, Bool.not_false,
    momentum_hessian x a ha, metric_hessian, (mixed_momentum x a).1, (mixed_momentum x a).2,
    gainAt, Bool.false_eq_true, ↓reduceIte, mul_zero, Complex.ofReal_zero, add_zero] at h
  unfold value
  apply mul_left_cancel₀ (by norm_num : (-4:ℂ) ≠ 0)
  rw [← h]
  have hc := (count_pos n).ne'
  rw [← Complex.ofReal_ofNat (n := 4), ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  field_simp
  ring

def transA : Vec ℝ := ![0, 1, -1]
def transB : Vec ℝ := ![-2, 1, 1]

theorem probe_eq : probe x = (3 : ℂ) • square x transA 1 + square x transB 1 := rfl

theorem probe_exact :
    Grid.gram (probe x) (value n d kinetic) = ((-(6 * count n) * d^2 : ℝ) : ℂ) := by
  have ha : ∑ i, transA i = 0 := by norm_num [Fin.sum_univ_succ, transA]
  have hb : ∑ i, transB i = 0 := by norm_num [Fin.sum_univ_succ, transB]
  have h1 : pair transA transA = 2 := by norm_num [pair, Fin.sum_univ_succ, transA]
  have h2 : pair transB transB = 6 := by norm_num [pair, Fin.sum_univ_succ, transB]
  rw [probe_eq, Grid.gram_add_left, Grid.gram_smul_left, map_ofNat, square_exact x transA d ha,
    square_exact x transB d hb, h1, h2]
  push_cast
  ring

theorem probe_shift (b c : ℂ) :
    Grid.gram (probe x) (b • value n d kinetic - c • (1 : Repeat.State)) =
      b * ((-(6 * count n) * d^2 : ℝ) : ℂ) := by
  rw [← Finite.realizes.inner, map_sub, inner_sub_right, Finite.realizes.inner, Finite.realizes.inner,
    Grid.gram_smul_right, Grid.gram_smul_right, probe_zero, probe_exact, mul_zero, sub_zero]

#print axioms square_exact
#print axioms transA
#print axioms transB
#print axioms probe_eq
#print axioms probe_exact
#print axioms probe_shift

end ADM.Split.FlatPair.Kin
