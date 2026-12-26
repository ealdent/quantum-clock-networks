import Formal.RingCode
import Formal.RingObservation

/-!
An explicit certificate for grouping the selected words. An assisting
computational string is split into the crossing Bell index and private
strings, one per group. Each group decodes an orthonormal column plus
its private string. This suffices to transfer the proof without assuming
that the super-laboratories carry out the original protocol.
-/
noncomputable section
namespace RingBundle
open RingProduct RingObservation RingAffine RingGap RingSignal RingLocal RingLabs
open RingRows RingTensor RingCode RingPure RingBell RingGram RingCrossing
open Matrix
open scoped ComplexOrder MatrixOrder

abbrev Active (m : Mode) := ↥(used m)
abbrev Team {E : Type} {m : Mode} (g : E → Active m) (p : Active m) :=
  {i : E // g i = p}

structure Grouping {E J K : Type} [Fintype E] (e : Basis E J K) (m : Mode) (S : Layout) where
  group : E → Active m
  bits : E → Four
  onto : Function.Surjective bits
  privateBits : Active m → Type
  [finite : ∀ p, Fintype (privateBits p)]
  [decide : ∀ p, DecidableEq (privateBits p)]
  [nonempty : ∀ p, Nonempty (privateBits p)]
  divide : J ≃ Index m × (∀ p, privateBits p)
  column : ∀ p : Active m, Input S p.val × privateBits p ↪ (Team group p → K)
  correct : ∀ x y j (p : Active m) (i : Team group p),
    column p (chosen m S x y (divide j).1 p.val,(divide j).2 p) i =
      e (RingGrid.word bits x y,j) i.val

attribute [instance] Grouping.finite Grouping.decide Grouping.nonempty

variable {E J K : Type} [Fintype E] [DecidableEq E] [Fintype J] [Fintype K] [DecidableEq K]
    {e : Basis E J K} {S : Layout} {m : Mode} (G : Grouping e m S)

theorem coeff_sq (I : Type) [Fintype I] : (coeff I)^2 = (Fintype.card I : ℝ)⁻¹ := by
  rw [coeff,one_div,Real.sq_sqrt (by positivity)]

theorem normalize {I P : Type} [Fintype I] [Fintype P] [DecidableEq P]
    (A : P → Type) [∀ p, Fintype (A p)] (φ : J ≃ I × (∀ p, A p)) :
    coeff J = coeff I * ∏ p, coeff (A p) := by
  have a : 0 ≤ coeff J := Real.sqrt_nonneg _
  have b : 0 ≤ coeff I * ∏ p, coeff (A p) :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))
  apply (sq_eq_sq₀ a b).mp
  rw [coeff_sq,mul_pow,coeff_sq,← Finset.prod_pow,Fintype.card_congr φ,Fintype.card_prod,
    Fintype.card_pi,Nat.cast_mul,Nat.cast_prod,mul_inv,← Finset.prod_inv_distrib]
  simp only [coeff_sq]

namespace Grouping

def restricted (M : States E K) : Labs S := fun p =>
  if h : p ∈ used m then
    reduce (G.column ⟨p,h⟩) (fun i => M i.val)
  else 0

def projected (u : Rows E K) : Bras S := fun p =>
  if h : p ∈ used m then
    reduceBra (G.column ⟨p,h⟩) (fun i => u i.val)
  else 0

omit [DecidableEq E] [Fintype J] [Fintype K] [DecidableEq K] in
theorem bra_entry (u : Rows E K) (p : Active m) (x : Input S p.val) :
    G.projected u p.val x =
    ↑(coeff (G.privateBits p)) * ∑ j, ∏ i : Team G.group p, u i.val (G.column p (x,j) i) := by
  rw [projected,dif_pos p.property]
  rfl

omit [DecidableEq E] [Fintype J] [Fintype K] [DecidableEq K] in
theorem row (u : Rows E K) : G.restricted (RingObservation.rank u) = rankOne (G.projected u) := by
  funext p
  by_cases hp : p ∈ used m
  · simp only [restricted,projected,RingObservation.rank,rankOne,dif_pos hp,reduce_pure]
  · ext i j
    simp [restricted,projected,rankOne,hp,pure_apply]

omit [DecidableEq E] [Fintype K] [DecidableEq K] in
theorem amplitude (u : Rows E K) :
    RingGrid.Realizes m G.bits (select (G.projected u)) (signal e u) := by
  intro x y
  let body (i : Index m) (p : Active m) (j : G.privateBits p) :=
    ∏ t : Team G.group p, u t.val (G.column p (chosen m S x y i p.val,j) t)
  have at_port (i : Index m) :
      rowEntry m (G.projected u) (chosen m S x y i) =
        (↑(∏ p, coeff (G.privateBits p)) : ℂ) * ∑ f : ∀ p, G.privateBits p, ∏ p, body i p (f p) := by
    rw [rowEntry,← Finset.prod_coe_sort,Complex.ofReal_prod,← Fintype.prod_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => G.bra_entry _ _ _
  have fact (j : J) :
      ∏ p, body (G.divide j).1 p ((G.divide j).2 p) =
        ∏ i, u i (e (RingGrid.word G.bits x y,j) i) := by
    simp only [body,G.correct]
    exact Fintype.prod_fiberwise G.group (fun i => u i (e (RingGrid.word G.bits x y,j) i))
  have sum :
      (∑ j, ∏ i, u i (e (RingGrid.word G.bits x y,j) i)) =
      ∑ i, ∑ f : ∀ p, G.privateBits p, ∏ p, body i p (f p) := by
    rw [← Fintype.sum_prod_type' (fun i (f : ∀ p, G.privateBits p) => ∏ p, body i p (f p)),
      ← Equiv.sum_comp G.divide]
    exact Finset.sum_congr rfl fun j _ => (fact j).symm
  rw [signal,reduceBra,sum,← RingCode.contract,normalize G.privateBits G.divide]
  simp only [at_port,← Finset.mul_sum,Complex.ofReal_mul,weight,← index_card,coeff]
  ring

omit [Fintype J] [DecidableEq K] in
theorem valid {M : States E K} (ok : ∀ i, BlockOK (M i)) (p : Site) :
    BlockOK (G.restricted M p) := by
  unfold restricted
  split
  · exact reduce_ok _ (fun i => ok i.val)
  · exact ⟨Matrix.PosSemidef.zero,by simp⟩

omit [Fintype J] [DecidableEq K] in
theorem valid_data {M : States E K} (ok : ∀ i, BlockOK (M i)) :
    Valid (read (G.restricted M)) := by
  have a := G.valid ok
  exact ⟨fun x => RingGram.restrict (a .endA) (block S.a x),
    fun x => RingGram.restrict (a .endC) (block S.c x),
    fun y => RingGram.restrict (a .hubB) (block S.b y),
    fun _ _ => ⟨diag_pos (a .satP).positive _, (diag_le (a .satP).positive _).trans (a .satP).bound⟩,
    fun _ _ => ⟨diag_pos (a .satQ).positive _, (diag_le (a .satQ).positive _).trans (a .satQ).bound⟩⟩

omit [DecidableEq E] [Fintype J] [Fintype K] [DecidableEq K] in
theorem affine : Separate G.restricted := by
  classical
  intro i M N h t
  funext p
  change G.restricted (RingAffine.mix t M N) p =
    RingAffine.mix t (G.restricted M p) (G.restricted N p)
  by_cases hp : p ∈ used m
  · simp only [restricted,dif_pos hp]
    exact reduce_separate (G.column ⟨p,hp⟩)
      (Function.Embedding.subtype (fun j => G.group j = ⟨p,hp⟩)) i M N h t
  · simp only [restricted,dif_neg hp,RingAffine.mix_const]

omit [DecidableEq E] [Fintype J] [Fintype K] [DecidableEq K] in
theorem locality {M N : States E K} {i : E} (h : Change i M N) :
    Changes (G.group i).val (G.restricted M) (G.restricted N) := by
  intro p ne
  by_cases hp : p ∈ used m
  · simp only [restricted,dif_pos hp]
    congr 1
    funext j
    apply h
    intro eq
    exact ne ((congrArg Subtype.val j.property).symm.trans
      (congrArg (fun k => (G.group k).val) eq))
  · simp only [restricted,dif_neg hp]

def testsAt (M : States E K) := born m (read (G.restricted M))

omit [DecidableEq E] [Fintype J] [Fintype K] [DecidableEq K] in
theorem tests_separate (z w : Cell) : Separate (fun M => G.testsAt M z w) := by
  intro i M N h t
  have local' : Local (read (G.restricted M)) (read (G.restricted N)) :=
    ⟨_,read_changes (G.locality h)⟩
  have eq := interpolate_born local' m t
  have d := G.affine i M N h t
  have read_eq : read (G.restricted (RingAffine.mix t M N)) =
      (1-t) • read (G.restricted M) + t • read (G.restricted N) := by
    rw [d]
    exact map_add (readLinear S) _ _ |>.trans
      (congrArg₂ (· + ·) (map_smul (readLinear S) _ _) (map_smul (readLinear S) _ _))
  simp only [testsAt,read_eq,eq]
  rfl

end Grouping
end RingBundle
