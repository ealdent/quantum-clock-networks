import LatticeChartSums
import LatticeExactContract

/-! # A bounded right inverse for the full joint harmonic sources -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 500000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeLift
open LatticeCharge (Site Data charge)

structure Source (y : (RHS E)) (r : ℝ) : Prop where
  scalar : Cost y.1 r
  vector : ∀ j, Weak (y.2 j) r
  centered : ∀ j s, avg (y.2 j s) = 0

variable {h : Tensor R} {X : (Mat E)} {y z : (RHS E)} {r u : ℝ}

theorem Source.add (hy : Source y r) (hz : Source z u) : Source (y+z) (r+u) :=
  ⟨hy.scalar.add hz.scalar,fun j => (hy.vector j).add (hz.vector j),fun j s => by
    simp only [Prod.snd_add,Pi.add_apply,map_add,hy.centered,hz.centered,add_zero]⟩

theorem Source.mono (hy : Source y r) (hu : r ≤ u) : Source y u :=
  ⟨hy.scalar.mono hu,fun j => (hy.vector j).mono hu,hy.centered⟩

theorem Source.neg (hy : Source y r) : Source (-y) r :=
  ⟨hy.scalar.neg,fun j => (hy.vector j).neg,fun j s => by
    simp only [Prod.snd_neg,Pi.neg_apply,map_neg,hy.centered,neg_zero]⟩

theorem tiny_zero {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → |x| ≤ ε) : x = 0 := by
  by_contra he
  exact (half_lt_self (abs_pos.mpr he)).not_ge (h _ (half_pos (abs_pos.mpr he)))

theorem Source.sep (hy : ∀ ε : ℝ, 0 < ε → Source y ε) : y = 0 := by
  apply Prod.ext
  · funext s
    apply eval_ext
    intro x
    change eval x (y.1 s) = eval x 0
    rw [map_zero]
    exact tiny_zero fun ε he => (hy ε he).scalar.eval s x
  · funext j s
    apply eval_ext
    intro x
    change eval x (y.2 j s) = eval x 0
    rw [map_zero]
    exact tiny_zero fun ε he => ((hy ε he).vector j).eval s x

/-- The linearization at the de Sitter data. -/
def linear : (Mat E) →+ (RHS E) where
  toFun A := (fun s => pair delta (A s), fun j s => divT chart (A s) j)
  map_zero' := by
    apply Prod.ext
    · funext s; exact pair_zero _
    · funext j s; simp [divT]
  map_add' A B := by
    apply Prod.ext
    · funext s; exact pair_add _ _ _
    · funext j s; exact congrFun (div_add (A s) (B s)) j

theorem div_mean (P : Tensor R) (j : I) : avg (divT chart P j) = 0 := by
  simp only [divT,map_sum,stokes,Finset.sum_const_zero]


structure Moves (η : Relation E) (y : RHS E) : Prop where
  scalar : ∀ ⦃s t : E⦄ ⦃u : Point⦄, η s t u → y.1 t = translate u (y.1 s)
  vector : ∀ ⦃s t : E⦄ ⦃u : Point⦄, η s t u → ∀ i, y.2 i t = translate u (y.2 i s)

structure Fixed (η : Relation E) (y : RHS E) (r : ℝ) : Prop where
  bound : Source y r
  moves : Moves η y

variable {η : Relation E}

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Moves.add (hy : Moves η y) (hz : Moves η z) : Moves η (y+z) := by
  constructor
  · intro s t u h
    simp only [Prod.fst_add,Pi.add_apply,hy.scalar h,hz.scalar h,translate_add]
  · intro s t u h i
    simp only [Prod.snd_add,Pi.add_apply,hy.vector h,hz.vector h,translate_add]

theorem Moves.sub (hy : Moves η y) (hz : Moves η z) : Moves η (y-z) := by
  constructor
  · intro s t u h
    simp only [Prod.fst_sub,Pi.sub_apply,hy.scalar h,hz.scalar h,translate_sub]
  · intro s t u h i
    simp only [Prod.snd_sub,Pi.sub_apply,hy.vector h,hz.vector h,translate_sub]

theorem Moves.neg (hy : Moves η y) : Moves η (-y) := by
  have hz : Moves η 0 := by
    constructor
    · intro s t u h; apply eval_ext; intro x; simp [eval_translate]
    · intro s t u h i; apply eval_ext; intro x; simp [eval_translate]
  simpa only [zero_sub] using hz.sub hy

theorem Equivariant.moves (hx : Equivariant η X) : Moves η (linear X) := by
  constructor
  · intro s t u h
    change pair delta (X t) = translate u (pair delta (X s))
    rw [hx h,pair_delta,pair_delta]
    simp only [diag,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      shifted,translate_add]
  · intro s t u h i
    change divT chart (X t) i = translate u (divT chart (X s) i)
    rw [hx h]
    simp only [divT,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      shifted,translate_add,d_translate]
end

theorem Fixed.add (hy : Fixed η y r) (hz : Fixed η z u) : Fixed η (y+z) (r+u) :=
  ⟨hy.bound.add hz.bound,hy.moves.add hz.moves⟩

theorem Fixed.mono (hy : Fixed η y r) (hu : r ≤ u) : Fixed η y u :=
  ⟨hy.bound.mono hu,hy.moves⟩

theorem Fixed.neg (hy : Fixed η y r) : Fixed η (-y) r :=
  ⟨hy.bound.neg,hy.moves.neg⟩

theorem Regular.linear (hx : Regular η X r) : Fixed η (LatticeChart.linear X) (3*r) :=
  ⟨⟨hx.cost.trace,fun j => hx.cost.div j,fun j s => div_mean (X s) j⟩,hx.aligned.eqv.moves⟩

#print axioms Regular.linear
end ADM.Quantum.LatticeChart
