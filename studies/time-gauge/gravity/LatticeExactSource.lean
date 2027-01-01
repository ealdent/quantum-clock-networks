import LatticeExactInverse
import LatticeExactContract

/-! # A bounded right inverse for the full joint harmonic sources -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 500000
open LatticeLift
open LatticeCharge (Site Data charge)

structure Source (y : RHS) (r : ℝ) : Prop where
  scalar : Cost y.1 r
  vector : ∀ j, Weak (y.2 j) r
  centered : ∀ j s, avg (y.2 j s) = 0

variable {h : Tensor R} {X : Mat} {y z : RHS} {r u : ℝ}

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

def linear : Mat →+ RHS where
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

theorem Safe.linear (hx : Safe h X r) : Source (LatticeExact.linear X) (3*r) :=
  ⟨hx.cost.trace,fun j => hx.cost.div j,fun j s => div_mean (X s) j⟩

theorem inverse (S : Finset Site) (x : Data) (hy : Source y r) :
    ∃ Z, Safe (metricField S x) Z (400*r) ∧ linear Z = y := by
  obtain ⟨T,ht,et⟩ := solve_trace S x hy.scalar
  choose V hv ev using fun i => solve_spike S x (hy.vector i) (hy.centered i) i
  refine ⟨T + V 0 + V 1 + V 2,?_,?_⟩
  · exact (((ht.add (hv 0)).add (hv 1)).add (hv 2)).mono (le_of_eq (by ring))
  · apply Prod.ext
    · funext s
      change pair delta ((T + V 0 + V 1 + V 2) s) = y.1 s
      simp only [Pi.add_apply,pair_add,(et s).1,(ev 0 s).1,(ev 1 s).1,(ev 2 s).1,add_zero]
    · funext j s
      change divT chart ((T + V 0 + V 1 + V 2) s) j = y.2 j s
      simp only [Pi.add_apply,div_add,(et s).2,(ev 0 s).2,(ev 1 s).2,(ev 2 s).2]
      fin_cases j <;> simp [spike]

theorem nonlinear (S : Finset Site) (x : Data) (F : Mat → RHS) (M : ℝ)
    (hm : 0 < M) (base : Source (F 0) (M/400))
    (lip : ∀ {X Y : Mat} {a : ℝ}, Safe (metricField S x) X (2*M) → 0 ≤ a → a ≤ 2*M →
      Safe (metricField S x) Y a → Source (F (X+Y) - F X - linear Y) (a/800)) :
    ∃ Z, Safe (metricField S x) Z (2*M) ∧ F Z = 0 := by
  refine solve (Safe (metricField S x)) Source linear F 400 M 3 (by norm_num) hm
    (by norm_num) Safe.zero (fun ha hb => ha.add hb) (fun ha hb => ha.mono hb)
    (Safe.complete hm) (fun ha hb => ha.add hb) (fun ha hb => ha.mono hb)
    Source.sep (fun ha => ha.linear) (fun _ hb => inverse S x hb.neg) base ?_
  intro X Y a hx h₀ h₁ hy
  norm_num
  exact lip hx h₀ h₁ hy

#print axioms nonlinear
#print axioms inverse
end ADM.Quantum.LatticeExact
