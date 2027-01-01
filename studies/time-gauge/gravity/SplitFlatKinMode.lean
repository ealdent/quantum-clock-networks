import SplitFlatKinBase

/-! # Diagonal canonical modes and their commutators -/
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


def mode (x : Cell n) (a : Vec ℝ) (p : Bool) : Repeat.End :=
  ∑ i, (a i : ℂ) • (Fock n).φ (x,(i,i),p)

private theorem raw (u v : Addr n Slot) :
    Repeat.act ((Fock n).φ u) ((Fock n).φ v) =
    (symp n u v : ℂ) • (1 : Repeat.End) := by
  rw [act_def, Family.ccr, W.quantum_law n Slot, smul_smul, ←mul_assoc, neg_mul,
    Complex.I_mul_I, neg_neg, one_mul]

theorem varies (x : Cell n) (a : Vec ℝ) (p : Bool) :
    Varies (Fock n) (mode x a p) (fun v => (if p then -count n else count n) * axis x a (!p) v) := by
  intro v
  rw [act_flip, mode, map_sum]
  simp only [map_smul,raw,smul_smul,← Finset.sum_smul,← neg_smul]
  congr 1
  push_cast
  rcases v with ⟨y,⟨i,j⟩,b⟩
  by_cases h : y = x
  · subst y
    by_cases g : i = j
    · subst j
      cases p <;> cases b <;> simp [symp, axis, apply_ite Complex.ofReal, mul_ite] <;> ring
    have r (k : I) : ¬ (i = k ∧ j = k) := fun t => g (t.1.trans t.2.symm)
    simp [symp, axis, g, r]
  simp [symp, axis, h]

theorem qq (x y : Cell n) (a b : Vec ℝ) :
    Repeat.act (mode x a false) (mode y b false) = 0 := by
  nth_rw 2 [mode]
  simp only [map_sum, map_smul, varies x a false _]
  simp [axis]

theorem pq (x y : Cell n) (a b : Vec ℝ) :
    Repeat.act (mode x a true) (mode y b false) =
      (if x = y then -(count n : ℂ) * pair a b else 0) • (1 : Repeat.End) := by
  nth_rw 2 [mode]
  rw [map_sum]
  simp only [map_smul, varies x a true _, smul_smul, ← Finset.sum_smul]
  by_cases h : x = y
  · subst y
    simp only [axis, Bool.not_true, and_self, ↓reduceIte, pair, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_neg, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  simp [axis, Ne.symm h, h]

theorem symmetric (x : Cell n) (a : Vec ℝ) (p : Bool) (v w : Repeat.State) :
    Grid.gram (mode x a p v) w = Grid.gram v (mode x a p w) := by
  have he (u : Addr n Slot) : Grid.gram ((Fock n).φ u v) w =
      Grid.gram v ((Fock n).φ u w) := by
    rw [←Family.W_one]
    exact Wave.Frame.wick_symmetric _ _ _ _
  rw [← Finite.realizes.inner, ← Finite.realizes.inner]
  simp only [mode, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, sum_inner, inner_sum,
    Finite.realizes.inner, Grid.gram_smul_left, Grid.gram_smul_right, Complex.conj_ofReal, he]

theorem mode_vac (x : Cell n) (a : Vec ℝ) :
    mode x a true 1 = Complex.I • (mode x a false 1) := by
  simp only [mode, LinearMap.sum_apply, LinearMap.smul_apply, P_on_vac, Finset.smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

#print axioms mode
#print axioms varies
#print axioms qq
#print axioms pq
#print axioms symmetric
#print axioms mode_vac

end ADM.Split.FlatPair.Kin
