import ClockFlow.Loop
import ClockFlow.Unitary

/-! A solution of the original detuned stationary constraint exists at
a specified cut value precisely for fixed vectors of a product of unitaries.
All components of such a solution are then unique. -/
noncomputable section
namespace ClockFlow

variable {P E : Type*} [Fintype P] [DecidableEq P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A L : Matrix P P ℂ} {c h : ℂ} {l : List P}

/-- All detunings are chosen simultaneously. The reference is also a contact. -/
def Occupied (A : Matrix P P ℂ) (T : P → E →ₗ[ℂ] E) (To : E →ₗ[ℂ] E)
    (h c : ℂ) (u : E) (o : E) (X : P → E) : Prop :=
  face To h (-c) o = u ∧ Closed A o X (To o) (fun i => T i (X i))

omit [FiniteDimensional ℂ E] in
theorem face_wire (ha : A * L = 1) (hl : L * A = 1)
    (line : Line (center (solo L) h) c l) (hn : c ≠ 0)
    (T : P → E →ₗ[ℂ] E) (To : E →ₗ[ℂ] E) (o : E) (X : P → E) :
    Closed A o X (To o) (fun i => T i (X i)) ↔
      Wire (fun i y => face (T i) (L i i - h) (-c) y)
           (fun i y => face (T i) (L i i - h) c y)
           X l (face To h c o) (face To h (-c) o) := by
  simp only [face_apply, neg_smul, ← sub_eq_add_neg]
  exact wire_iff ha hl line hn (fun i y => T i y) To o X

theorem dynamics (ha : A * L = 1) (hl : L * A = 1)
    (line : Line (center (solo L) h) c l)
    (herm : L.IsHermitian) (hh : star h = h) (hc : star c = -c) (hn : c ≠ 0)
    {T : P → E →ₗ[ℂ] E} (ht : ∀ i, (T i).IsSymmetric)
    {To : E →ₗ[ℂ] E} (ho : To.IsSymmetric) :
    ∃ (U : P → E ≃ₗᵢ[ℂ] E) (V : E ≃ₗᵢ[ℂ] E),
      (∀ i y, U i (face (T i) (L i i - h) (-c) y) = face (T i) (L i i - h) c y) ∧
      (∀ y, V (face To h (-c) y) = face To h c y) ∧
      ∀ u, (∃ o X, Occupied A T To h c u o X) ↔ run (fun i => ⇑(U i)) l (V u) = u := by
  have hd (i : P) : star (L i i - h) = L i i - h := by rw [star_sub, herm.apply, hh]
  choose U gates using fun i => unitary_contact (ht i) (hd i) hc hn
  obtain ⟨V,ref⟩ := unitary_contact ho hh hc hn
  refine ⟨U,V,gates,ref,fun u => ?_⟩
  have hm : star (-c) = - -c := by rw [star_neg, hc]
  have onto (i : P) := (face_bijective (ht i) (hd i) hm (neg_ne_zero.mpr hn)).2
  have ref_onto := (face_bijective ho hh hm (neg_ne_zero.mpr hn)).2
  simp only [Occupied, face_wire ha hl line hn]
  exact closes_iff (U := fun i => ⇑(U i)) (V := ⇑V) line.nodup onto gates ref_onto ref u

theorem unique_state (ha : A * L = 1) (hl : L * A = 1)
    (line : Line (center (solo L) h) c l)
    (herm : L.IsHermitian) (hh : star h = h) (hc : star c = -c) (hn : c ≠ 0)
    {T : P → E →ₗ[ℂ] E} (ht : ∀ i, (T i).IsSymmetric)
    {To : E →ₗ[ℂ] E} (ho : To.IsSymmetric)
    {u o o' : E} {X X' : P → E}
    (a : Occupied A T To h c u o X) (b : Occupied A T To h c u o' X') :
    o = o' ∧ X = X' := by
  have hm : star (-c) = - -c := by rw [star_neg, hc]
  have ne := neg_ne_zero.mpr hn
  have eo := (face_bijective ho hh hm ne).1 (a.1.trans b.1.symm)
  subst o'
  have first := (face_wire ha hl line hn T To o X).mp a.2
  have second := (face_wire ha hl line hn T To o X').mp b.2
  have hd (i : P) : star (L i i - h) = L i i - h := by rw [star_sub, herm.apply, hh]
  exact ⟨rfl,funext fun i => first.unique second
    (fun j => (face_bijective (ht j) (hd j) hm ne).1) i (line.covers i)⟩

end ClockFlow
