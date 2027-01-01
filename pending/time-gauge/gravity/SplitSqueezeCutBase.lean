import SplitSqueezeGenerator
import SplitCap

/-! # Real chart expansion of the uniformly squeezed normal -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat FlatPair
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

def op (n : ℕ) (d r : ℝ) : Repeat.End := (grid n (normal 1)).wick (system n d r)

theorem op_vacuum (n : ℕ) (d r : ℝ) : op n d r 1 = state n d r := rfl

/-- The same finite occupation sets as in the unsqueezed dynamics. -/
def capped (j : ℕ) (d r : ℝ) : Finite.Space →L[ℂ] Finite.Space :=
  FiniteCut.bounded Finite.embed (FiniteCut.cutoff j) (op (W.index j) d r)

variable {n : ℕ}

/-- A real combination of ordinary Wick words. Every squeeze factor is
attached to the original word, before expanding the metric displacement. -/
def squeezedChart (d r : ℝ) (P : Chart n Slot) : Chart n Slot :=
  Block.collect P.terms fun i =>
    (affineWord (diagStep n) d (P.w i)).scale (P.c i * mono (weight r) (P.w i))

theorem squeezedChart_wick (d r : ℝ) (P : Chart n Slot) :
    P.wick (system n d r) = (squeezedChart d r P).wick (Fock n) := by
  rw [squeezedChart, Block.wick_collect, Block.wick, system]
  refine sum_congr rfl fun i _ => ?_
  rw [stretch_word, affine_word_wick, Block.wick_scale, Complex.ofReal_mul, mul_smul]

private theorem affine_degree {ι : Type} (z : ι → ℝ) (d : ℝ) (l : List ι) :
    (affineWord z d l).Degree l.length := by
  induction l with
  | nil => rw [affineWord]; exact Block.deg_atom _ le_rfl
  | cons a l ih =>
    have h : (prefixBlock a (affineWord z d l)).Degree (l.length + 1) :=
      fun i hi => Nat.succ_le_succ (ih i hi)
    rw [affineWord, List.length_cons]
    have ht := (ih.scale (z a)).plus (h.scale d)
    rw [max_eq_right (Nat.le_succ _)] at ht
    exact ht

theorem squeezedChart_degree (d r : ℝ) {P : Chart n Slot} {k : ℕ} (hp : P.Degree k) :
    (squeezedChart d r P).Degree k := by
  apply Block.deg_collect
  intro i hi
  apply Block.Degree.scale
  exact fun a ha => (affine_degree _ _ _ a ha).trans (hp i hi)

theorem normal_degree (n : ℕ) : (grid n (normal 1)).Degree 10 := by
  apply Block.Degree.scale
  apply Block.deg_collect
  intro x _
  simp only [normal, expand]
  exact (Block.deg_atom _ (d := 0) le_rfl).prod
    ((Cost.kinetic_degree x).plus (Cost.potential_degree x))

theorem symmetric (n : ℕ) (d r : ℝ) (u v : Repeat.State) :
    Grid.gram (op n d r u) v = Grid.gram u (op n d r v) := by
  rw [op, squeezedChart_wick]
  exact W.wick_sym n _ u v

theorem capped_self (j : ℕ) (d r : ℝ) : IsSelfAdjoint (capped j d r) :=
  FiniteCut.bounded_self Finite.realizes (FiniteCut.cutoff j) (symmetric _ _ _)

theorem capped_finite (j : ℕ) (d r : ℝ) :
    FiniteDimensional ℂ (LinearMap.range (capped j d r).toLinearMap) :=
  FiniteCut.finite_rank Finite.realizes _ _

theorem capped_test (j : ℕ) (d r : ℝ) (v : Repeat.State) :
    capped j d r (Finite.embed v) =
      Finite.embed (FiniteCut.compress (FiniteCut.cutoff j) (op (W.index j) d r) v) :=
  FiniteCut.bounded_test Finite.realizes _ _ _

#print axioms op
#print axioms op_vacuum
#print axioms capped
#print axioms squeezedChart
#print axioms squeezedChart_wick
#print axioms squeezedChart_degree
#print axioms normal_degree
#print axioms symmetric
#print axioms capped_self
#print axioms capped_finite
#print axioms capped_test

end ADM.Split.Squeeze
