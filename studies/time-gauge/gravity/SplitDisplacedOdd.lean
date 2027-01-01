import SplitDisplacedOddBase
import SplitCenter
import SplitNodalWickBase
import SplitPointDDBase

/-! # Displaced odd translation brackets with arbitrary finite observables -/
noncomputable section
namespace ADM.Split.DisplacedOdd
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open SplitWick.Domain.Spatial (Translation)
open Semi (displaced)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {n : ℕ} {d : ℝ} {X : Vec R}

/-- Equality of polynomial symbols on the whole real grid preserves exactness,
including for a displaced family whose commutator has scale d². -/
theorem of_eval_left (x : Raw n) (d : ℝ) {P P' Q : Chart n Slot}
    (h : Exact (displaced (Fock n) x d) P Q) (he : ∀ y, P.eval y = P'.eval y) :
    Exact (displaced (Fock n) x d) P' Q := by
  have hb : ∀ y, (bracket (symp n) P Q).eval y = (bracket (symp n) P' Q).eval y := by
    rw [eval_bracket, eval_bracket, funext he]
    exact fun _ => rfl
  have hf : first (displaced (Fock n) x d) P Q = first (displaced (Fock n) x d) P' Q := by
    rw [← NodalWick.wick_first, ← NodalWick.wick_first, wick_ext _ hb]
  rw [Exact, ← wick_ext _ he, ← hf]
  exact h

theorem odd_exact (x : Raw n) (d : ℝ) (a : Cell n → ℝ) (ha : ∀ y, a (-y) = -a y)
    (Q : Chart n Slot) : Exact (displaced (Fock n) x d) (kernel a) Q :=
  odd_of_covariance (NodalWick.covariance x d) a ha Q

theorem centered_exact (x : Raw n) (d : ℝ) (h : Translation X) (Q : Chart n Slot) :
    Exact (displaced (Fock n) x d) (grid n (centered X)) Q :=
  of_eval_left x d (DisplacedOdd.odd_exact x d _ (center_odd X n) Q) (center_eval h)

/-- The divided commutator identity holds on the full polynomial domain. -/
theorem translation_operator (x : Raw n) (hd : d ≠ 0) (e g : E)
    (h : Translation X) (he : e.grid n = (centered X).grid n) :
    Semi.Test.D d (Semi.raw [.leaf e] d x) (Semi.raw [.leaf g] d x) =
      (bracket (symp n) (grid n e) (grid n g)).wick (displaced (Fock n) x d) := by
  rw [NodalWick.raw_leaf, NodalWick.raw_leaf]
  apply NodalWick.divided x hd
  apply of_eval_left x d (DisplacedOdd.centered_exact x d h _)
  rw [eval_grid, eval_grid, he]
  exact fun _ => rfl

theorem constant_pair (x : Raw n) (hd : d ≠ 0) (e g : E)
    (h : Translation X) (he : e.grid n = (centered X).grid n) :
    Grid.gram 1 (Semi.Test.D d (Semi.raw [.leaf e] d x) (Semi.raw [.leaf g] d x) 1) =
      (poisson (e.grid n) (g.grid n) x : ℂ) := by
  rw [translation_operator x hd e g h he, ← vact, FlatPair.vac_displaced, eval_bracket,
    eval_grid, eval_grid]

theorem translation_e0 : Translation e0 := by
  intro i
  by_cases hi : i = 0 <;> simp [e0, hi, avg_one]

theorem translation_pair (x : Raw n) (hd : d ≠ 0) (e g : E)
    (he : e.grid n = (centered e0).grid n) :
    Grid.gram 1 (Semi.Test.D d (Semi.raw [.leaf e] d x) (Semi.raw [.leaf g] d x) 1) =
      (poisson (e.grid n) (g.grid n) x : ℂ) :=
  constant_pair x hd e g translation_e0 he

/-- With zero offset the nodal expression agrees on every raw configuration. -/
theorem local_grid (n : ℕ) (h : Translation X) :
    (PointDD.localShift X).grid n = (centered X).grid n := by
  funext z
  change mean n (fun s => read z s (PointDD.localShift X)) =
    mean n (fun s => read z s (centered X))
  apply congrArg (mean n)
  funext s
  have hd (i k : I) : read z s (.step (.diff i r1) (.coeff (X k))) = 0 := by
    rw [h k, read_diff, read_coeff, read_coeff, map_smul, map_smul, map_one, map_one,
      sub_self, mul_zero]
  simp only [PointDD.localShift, EvenNode.directed, centered, pairE, read_total, read_mul,
    read_add, hd, mul_zero, add_zero, EvenNode.movedDBy, dq, symField, read_move,
    PointDD.origin_site]

theorem local_pair (x : Raw n) (hd : d ≠ 0) (e g : E)
    (he : e.grid n = (PointDD.localShift e0).grid n) :
    Grid.gram 1 (Semi.Test.D d (Semi.raw [.leaf e] d x) (Semi.raw [.leaf g] d x) 1) =
      (poisson (e.grid n) (g.grid n) x : ℂ) :=
  translation_pair x hd e g (he.trans (local_grid n translation_e0))

#print axioms of_eval_left
#print axioms odd_exact
#print axioms centered_exact
#print axioms translation_operator
#print axioms constant_pair
#print axioms translation_e0
#print axioms translation_pair
#print axioms local_grid
#print axioms local_pair
end ADM.Split.DisplacedOdd
