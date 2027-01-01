import SplitSemiTailBase
import SplitFlatVac

/-! Displaced Wick quantization with the divided commutator at finite scale. -/
noncomputable section
namespace ADM.Split.NodalWick
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {d : ℝ}

open Semi (displaced)

theorem covariance (x : Raw n) (d : ℝ) :
    (displaced (Fock n) x d).C = Grid.C (d * Wave.Cube.siteScale (n+1)) := by
  funext a b
  rw [Semi.displaced_C]
  change (d : ℂ)^2 * Grid.C (Wave.Cube.siteScale (n+1)) a b = _
  simp only [Grid.C, Complex.ofReal_mul]
  split
  · cases a.2.2 <;> cases b.2.2 <;> ring
  · rw [mul_zero]

private theorem wick_single (x : Raw n) (d : ℝ) (l m : List (Addr n Slot)) :
    (((d ^ 2 : ℝ) : ℂ) * Complex.I) •
      (reduce (symp n) l m).wick (displaced (Fock n) x d) =
        (displaced (Fock n) x d).single l m := by
  have h (a b : Addr n Slot) :
      (displaced (Fock n) x d).C a b - (displaced (Fock n) x d).C b a =
        (((d ^ 2 : ℝ) : ℂ) * Complex.I) * (symp n a b : ℂ) := by
    rw [Semi.displaced_C, Semi.displaced_C, ← mul_sub, W.quantum_law n Slot a b,
      Complex.ofReal_pow, mul_assoc]
  simp only [reduce, wick_per, Block.wick_atom, Family.single, h, mul_smul, slots_index, Finset.smul_sum]

theorem wick_first (x : Raw n) (d : ℝ) (P Q : Chart n Slot) :
    (((d ^ 2 : ℝ) : ℂ) * Complex.I) •
      (bracket (symp n) P Q).wick (displaced (Fock n) x d) =
        first (displaced (Fock n) x d) P Q := by
  simp only [bracket, Block.wick_collect, Block.wick_scale, Finset.smul_sum, first,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm, wick_single]

/-- When higher contractions cancel, dividing by i d² leaves exactly the
Wick operator of the lattice Poisson bracket. -/
theorem divided (x : Raw n) (hd : d ≠ 0) {P Q : Chart n Slot}
    (h : Exact (displaced (Fock n) x d) P Q) :
    Semi.Test.D d (P.wick (displaced (Fock n) x d)) (Q.wick (displaced (Fock n) x d)) =
      (bracket (symp n) P Q).wick (displaced (Fock n) x d) := by
  have hn : ((d ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hd)
  rw [Semi.Test.D, h, ← wick_first, smul_smul, mul_mul_mul_comm, inv_mul_cancel₀ hn,
    one_mul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem divided_vacuum (x : Raw n) (hd : d ≠ 0) {P Q : Chart n Slot}
    (h : Exact (displaced (Fock n) x d) P Q) :
    Grid.gram 1 (Semi.Test.D d (P.wick (displaced (Fock n) x d))
      (Q.wick (displaced (Fock n) x d)) 1) = (poisson P.eval Q.eval x : ℂ) := by
  rw [divided x hd h, ← vact, FlatPair.vac_displaced, eval_bracket]

theorem raw_leaf (x : Raw n) (d : ℝ) (e : E) :
    Semi.raw [.leaf e] d x = (grid n e).wick (displaced (Fock n) x d) := by
  simp only [Semi.raw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Semi.tree]

theorem raw_fork (x : Raw n) (d : ℝ) (s t : SplitLimit.Tree Slot) :
    Semi.raw [.fork s t] d x = Semi.Test.D d (Semi.raw [s] d x) (Semi.raw [t] d x) := by
  simp only [Semi.raw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Semi.tree, Semi.lie, Semi.Test.D]

theorem leaf (x : Raw n) (d : ℝ) (e : E) :
    Grid.gram 1 (Semi.raw [.leaf e] d x 1) = (e.grid n x : ℂ) := by
  rw [raw_leaf, ← vact, FlatPair.vac_displaced, eval_grid]

theorem pair (x : Raw n) (hd : d ≠ 0) {e g : E}
    (h : Exact (displaced (Fock n) x d) (grid n e) (grid n g)) :
    Grid.gram 1 (Semi.raw [.fork (.leaf e) (.leaf g)] d x 1) =
      (poisson (e.grid n) (g.grid n) x : ℂ) := by
  rw [raw_fork, raw_leaf, raw_leaf, divided_vacuum x hd h, eval_grid, eval_grid]

#print axioms covariance
#print axioms wick_first
#print axioms divided
#print axioms divided_vacuum
#print axioms raw_leaf
#print axioms raw_fork
#print axioms leaf
#print axioms pair

end ADM.Split.NodalWick
