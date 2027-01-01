import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Real.Sqrt
import Unique

/- Divisions near one another. `Divisions` gives every admissible
   division one label. Here the label is shown to depend continuously on
   the division, and the reverse: the admissible divisions up to
   equivalence, with the topology they get from the matrices that move
   the first division, are the set of labels with its usual topology.
   The proof uses that the unitary matrices form a compact set, so the
   pairs of a division and its label form a compact set too. -/
namespace Near
open Matrix Divisions
open scoped Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m n : ι → ℕ) (ε : ι → ℝ)

/-- The unitary matrices on a finite set of levels form a compact set. -/
theorem unitary_compact (K : Type*) [Fintype K] [DecidableEq K] :
    IsCompact {U : Matrix K K ℂ | U ∈ unitaryGroup K ℂ} := by
  have box : IsCompact
      (Set.univ.pi fun _ : K => Set.univ.pi fun _ : K => Metric.closedBall (0 : ℂ) 1 :
        Set (Matrix K K ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine box.of_isClosed_subset ?_ fun U hU => ?_
  · have e : {U : Matrix K K ℂ | U ∈ unitaryGroup K ℂ} = {U | Uᴴ * U = 1} := by
      ext U
      exact mem_unitaryGroup_iff'
    rw [e]
    exact isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const
  · intro i _ j _
    rw [mem_closedBall_zero_iff]
    exact entry_norm_bound_of_unitary hU i j

omit [DecidableEq ι] in
/-- The labels form a closed set. -/
theorem labels_closed (r : ι → ℕ) : IsClosed (Family.Labels r) := by
  have c : ∀ e (k : Fin (r e)), Continuous fun s : ∀ e, Fin (r e) → ℝ => s e k := fun e k =>
    (continuous_apply k).comp (continuous_apply e)
  have anti : IsClosed {s : ∀ e, Fin (r e) → ℝ | ∀ e, Antitone (s e)} := by
    simp only [Antitone, Set.setOf_forall]
    exact isClosed_iInter fun e => isClosed_iInter fun k => isClosed_iInter fun l =>
      isClosed_iInter fun _ => isClosed_le (c e l) (c e k)
  have pos : IsClosed {s : ∀ e, Fin (r e) → ℝ | ∀ e k, 0 ≤ s e k} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun e => isClosed_iInter fun k => isClosed_le continuous_const (c e k)
  have one : IsClosed {s : ∀ e, Fin (r e) → ℝ | ∑ e, ∑ k, s e k = 1} :=
    isClosed_eq (continuous_finset_sum _ fun e _ => continuous_finset_sum _ fun k _ => c e k)
      continuous_const
  exact anti.inter (pos.inter one)

omit [DecidableEq ι] in
/-- The labels form a compact set. -/
theorem labels_compact (r : ι → ℕ) : IsCompact (Family.Labels r) := by
  have box : IsCompact
      (Set.univ.pi fun e : ι => Set.univ.pi fun _ : Fin (r e) => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine box.of_isClosed_subset (labels_closed r) fun s hs e _ k _ => ⟨hs.2.1 e k, ?_⟩
  rw [← hs.2.2]
  exact (Finset.single_le_sum (f := fun k => s e k) (fun k _ => hs.2.1 e k)
    (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun e => ∑ k, s e k)
      (fun e _ => Finset.sum_nonneg fun k _ => hs.2.1 e k) (Finset.mem_univ e))

omit [Fintype ι] in
/-- The vector with a given label depends continuously on the label. -/
theorem model_continuous : Continuous (model m n) := by
  have block : Continuous fun s : ∀ e, Fin (min (m e) (n e)) → ℝ => Orbits.model m n s := by
    refine continuous_pi fun e => ?_
    unfold Orbits.model Schmidt.diag
    refine (continuous_const.matrix_mul (Continuous.matrix_diagonal ?_)).matrix_mul
      continuous_const
    exact continuous_pi fun k => Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp ((continuous_apply k).comp (continuous_apply e)))
  have full : Continuous fun s : ∀ e, Fin (min (m e) (n e)) → ℝ =>
      (blockDiagonal' (Orbits.model m n s))ᵀ := block.matrix_blockDiagonal'.matrix_transpose
  exact continuous_pi fun p => full.matrix_elem p.2 p.1

/-- A clock part times a part of the rest depends continuously on the
    two parts. -/
theorem kronecker_continuous {X I J : Type*} [TopologicalSpace X] {A : X → Matrix I I ℂ}
    {B : X → Matrix J J ℂ} (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x => A x ⊗ₖ B x :=
  continuous_matrix fun i j => (hA.matrix_elem i.1 j.1).mul (hB.matrix_elem i.2 j.2)

/-- **The pairs of a division and its label form a compact set.** -/
theorem graph_compact (Ω : Levels m × Levels n → ℂ) :
    IsCompact {p : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ ×
        (∀ e, Fin (min (m e) (n e)) → ℝ) |
      p.2 ∈ (Family.Labels fun e => min (m e) (n e)) ∧ HasLabel m n ε Ω p.1 p.2} := by
  have hQ : IsCompact ((Family.Labels fun e => min (m e) (n e)) ×ˢ
      ({M : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ |
          M ∈ unitaryGroup (Levels m × Levels n) ℂ} ×ˢ
        ({u : Matrix (Levels m) (Levels m) ℂ | u ∈ unitaryGroup (Levels m) ℂ} ×ˢ
          {v : Matrix (Levels n) (Levels n) ℂ | v ∈ unitaryGroup (Levels n) ℂ}))) :=
    (labels_compact _).prod ((unitary_compact _).prod ((unitary_compact _).prod
      (unitary_compact _)))
  have closed : IsClosed {q : (∀ e, Fin (min (m e) (n e)) → ℝ) ×
      Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ ×
      Matrix (Levels m) (Levels m) ℂ × Matrix (Levels n) (Levels n) ℂ |
      constraint m n ε * q.2.1 = q.2.1 * constraint m n ε ∧ q.2.1 *ᵥ model m n q.1 = Ω} :=
    (isClosed_eq (continuous_const.matrix_mul continuous_snd.fst)
      (continuous_snd.fst.matrix_mul continuous_const)).inter
    (isClosed_eq (continuous_snd.fst.matrix_mulVec
      ((model_continuous m n).comp continuous_fst)) continuous_const)
  have cont : Continuous fun q : (∀ e, Fin (min (m e) (n e)) → ℝ) ×
      Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ ×
      Matrix (Levels m) (Levels m) ℂ × Matrix (Levels n) (Levels n) ℂ =>
      (q.2.1 * (q.2.2.1 ⊗ₖ q.2.2.2), q.1) :=
    (continuous_snd.fst.matrix_mul
      (kronecker_continuous continuous_snd.snd.fst continuous_snd.snd.snd)).prodMk continuous_fst
  convert (hQ.inter_right closed).image cont using 1
  ext ⟨W, s⟩
  constructor
  · rintro ⟨hs, M, hM, u, hu, v, hv, c, e, o⟩
    exact ⟨(s, M, u, v), ⟨⟨hs, hM, hu, hv⟩, c, o⟩, Prod.ext e.symm rfl⟩
  · rintro ⟨⟨s', M, u, v⟩, ⟨⟨hs, hM, hu, hv⟩, c, o⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hs, M, hM, u, hu, v, hv, c, rfl, o⟩

/-- The admissible divisions form a compact set. -/
theorem admissible_compact (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1) :
    IsCompact {W | Admissible m n ε W} := by
  have e : {W | Admissible m n ε W} =
      Prod.fst '' {p : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ ×
        (∀ e, Fin (min (m e) (n e)) → ℝ) |
        p.2 ∈ (Family.Labels fun e => min (m e) (n e)) ∧ HasLabel m n ε Ω p.1 p.2} := by
    ext W
    constructor
    · intro hW
      obtain ⟨s, hs, l⟩ := has_label m n ε hε Ω hΩ nΩ W hW
      exact ⟨(W, s), ⟨hs, l⟩, rfl⟩
    · rintro ⟨⟨W', s⟩, ⟨-, l⟩, rfl⟩
      exact admissible_of_label m n ε Ω W' s l
  rw [e]
  exact (graph_compact m n ε Ω).image continuous_fst

/-- A function whose graph over a set is compact is continuous on the
    set. -/
theorem continuous_of_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (f : X → Y) (s : Set X) (hG : IsCompact {p : X × Y | p.1 ∈ s ∧ p.2 = f p.1}) :
    ContinuousOn f s := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨Prod.fst '' ({p : X × Y | p.1 ∈ s ∧ p.2 = f p.1} ∩ Prod.snd ⁻¹' t),
    ((hG.inter_right (ht.preimage continuous_snd)).image continuous_fst).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hs⟩
    exact ⟨⟨(x, f x), ⟨⟨hs, rfl⟩, hx⟩, rfl⟩, hs⟩
  · rintro ⟨⟨⟨x', y⟩, ⟨⟨-, e⟩, hy⟩, rfl⟩, hs⟩
    have e' : y = f x' := e
    have hy' : y ∈ t := hy
    rw [e'] at hy'
    exact ⟨hy', hs⟩

/-- **Divisions near one another have labels near one another.** Any
    map that gives every admissible division its label is continuous on
    the admissible divisions. -/
theorem label_continuous (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (nΩ : star Ω ⬝ᵥ Ω = 1)
    (lab : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ →
      ∀ e, Fin (min (m e) (n e)) → ℝ)
    (hlab : ∀ W, Admissible m n ε W →
      lab W ∈ (Family.Labels fun e => min (m e) (n e)) ∧ HasLabel m n ε Ω W (lab W)) :
    ContinuousOn lab {W | Admissible m n ε W} := by
  refine continuous_of_graph lab _ ?_
  have e : {p : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ ×
        (∀ e, Fin (min (m e) (n e)) → ℝ) |
        p.1 ∈ {W | Admissible m n ε W} ∧ p.2 = lab p.1} =
      {p | p.2 ∈ (Family.Labels fun e => min (m e) (n e)) ∧ HasLabel m n ε Ω p.1 p.2} := by
    ext ⟨W, s⟩
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hW, rfl⟩
      exact hlab W hW
    · rintro ⟨hs, l⟩
      have hW := admissible_of_label m n ε Ω W s l
      exact ⟨hW, label_eq m n ε hε Ω nΩ W W s (lab W) hs (hlab W hW).1 l (hlab W hW).2
        (Unique.refl m n ε Ω W)⟩
  rw [e]
  exact graph_compact m n ε Ω

/-- The admissible divisions, two of them related when they are
    equivalent for the vector `Ω`. -/
def classes (Ω : Levels m × Levels n → ℂ) :
    Setoid {W : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ //
      Admissible m n ε W} where
  r W₁ W₂ := Equivalent m n ε Ω W₁.1 W₂.1
  iseqv := ⟨fun W => Unique.refl m n ε Ω W.1, fun h => Unique.symm m n ε Ω _ _ h,
    fun h k => Unique.trans m n ε Ω _ _ _ h k⟩

/-- **The divisions up to equivalence are the labels, as spaces.** Let
    `Ω` be a physical vector of length one. Give the admissible divisions
    the topology of the matrices that move the first division, and the
    classes of equivalent divisions the topology this gives them. The map
    that sends a class to the label of its divisions is a homeomorphism
    onto the set of labels. So a set of labels is open exactly when the
    divisions with those labels form an open set of admissible
    divisions. -/
theorem homeomorphic (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1) :
    ∃ h : Quotient (classes m n ε Ω) ≃ₜ (Family.Labels fun e => min (m e) (n e)),
      ∀ W, HasLabel m n ε Ω W.1 (h (Quotient.mk (classes m n ε Ω) W)).1 := by
  classical
  haveI : CompactSpace {W : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ //
      Admissible m n ε W} :=
    isCompact_iff_compactSpace.mp (admissible_compact m n ε hε Ω hΩ nΩ)
  obtain ⟨lab, hlab⟩ : ∃ lab : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ →
      ∀ e, Fin (min (m e) (n e)) → ℝ, ∀ W, Admissible m n ε W →
      lab W ∈ (Family.Labels fun e => min (m e) (n e)) ∧ HasLabel m n ε Ω W (lab W) := by
    refine ⟨fun W => if h : Admissible m n ε W
      then Classical.choose (has_label m n ε hε Ω hΩ nΩ W h) else 0, fun W h => ?_⟩
    simp only [dif_pos h]
    exact Classical.choose_spec (has_label m n ε hε Ω hΩ nΩ W h)
  let f : {W : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ // Admissible m n ε W} →
      (Family.Labels fun e => min (m e) (n e)) := fun W => ⟨lab W.1, (hlab W.1 W.2).1⟩
  have fc : Continuous f :=
    Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp
      (label_continuous m n ε hε Ω nΩ lab hlab)) _
  have resp : ∀ a b, (classes m n ε Ω).r a b → f a = f b := fun a b h =>
    Subtype.ext (label_eq m n ε hε Ω nΩ a.1 b.1 _ _ (hlab a.1 a.2).1 (hlab b.1 b.2).1
      (hlab a.1 a.2).2 (hlab b.1 b.2).2 h)
  have inj : Function.Injective (Quotient.lift f resp) := by
    intro x y
    refine Quotient.inductionOn₂ x y fun a b e => Quotient.sound ?_
    have e' : lab a.1 = lab b.1 := congrArg Subtype.val e
    have la := (hlab a.1 a.2).2
    rw [e'] at la
    exact equivalent_of_label m n ε Ω a.1 b.1 _ la (hlab b.1 b.2).2
  have surj : Function.Surjective (Quotient.lift f resp) := by
    rintro ⟨s, hs⟩
    obtain ⟨W, hW, l⟩ := label_reached m n ε hε Ω hΩ nΩ s hs
    exact ⟨Quotient.mk _ ⟨W, hW⟩, Subtype.ext
      (label_eq m n ε hε Ω nΩ W W _ s (hlab W hW).1 hs (hlab W hW).2 l
        (Unique.refl m n ε Ω W))⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨inj, surj⟩)
    (fc.quotient_lift resp), fun W => (hlab W.1 W.2).2⟩

#print axioms unitary_compact
#print axioms labels_closed
#print axioms labels_compact
#print axioms model_continuous
#print axioms kronecker_continuous
#print axioms graph_compact
#print axioms admissible_compact
#print axioms continuous_of_graph
#print axioms label_continuous
#print axioms classes
#print axioms homeomorphic
end Near
