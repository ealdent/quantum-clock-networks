import Turn
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Analysis.Complex.Basic

/- The other half: with an infinite speed of light there is a line of
   readings, and what it shows is the time. -/
namespace Newton
open Set Topology Turn
open scoped TensorProduct

/-- No speed limit. -/
abbrev N0 : (0 : ℝ) ≤ 0 := le_refl 0

/-- Later by a number that does not depend on place or velocity. -/
def Later (U : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  (U 0 0 = 1 ∧ U 0 1 = 0 ∧ U 0 2 = 0 ∧ U 0 3 = 0) ∧
    (U 4 0 = 0 ∧ U 4 1 = 0 ∧ U 4 2 = 0 ∧ U 4 3 = 0 ∧ U 4 4 = 1)

theorem later_mul {U V : Matrix (Fin 5) (Fin 5) ℝ} (hU : Later U) (hV : Later V) :
    Later (U * V) ∧ (U * V) 0 4 = U 0 4 + V 0 4 := by
  obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3, b4⟩ := hU
  obtain ⟨⟨c0, c1, c2, c3⟩, d0, d1, d2, d3, d4⟩ := hV
  have sum : ∀ i j, (U * V) i j = U i 0 * V 0 j + U i 1 * V 1 j + U i 2 * V 2 j + U i 3 * V 3 j +
      U i 4 * V 4 j := fun i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_five]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [sum, a0, a1, a2, a3, b0, b1, b2, b3, b4, c0, c1, c2, c3, d0, d1, d2, d3, d4, add_comm]

/-- Moves that are `Later`, with their inverses. -/
def late : Subgroup Moves where
  carrier := {U | Later U.val ∧ Later U.inv}
  one_mem' := by
    have : Later (1 : Matrix (Fin 5) (Fin 5) ℝ) := by unfold Later; simp
    exact ⟨this, this⟩
  mul_mem' := fun hU hV => ⟨(later_mul hU.1 hV.1).1, (later_mul hV.2 hU.2).1⟩
  inv_mem' := fun h => ⟨h.2, h.1⟩

theorem sym_late (g : Sym N0) : Later (g : Moves).val := by
  have : g ∈ late.comap (Sym N0).subtype := all_of (h := N0) (N := late.comap (Sym N0).subtype)
    (fun t x y w => ⟨by simp [Later, gs, s, S], by simp [Later, gs, s, S]⟩)
    (fun θ => ⟨by simp [Later, gz, z, Z], by simp [Later, gz, z, Z]⟩)
    (fun θ => ⟨by simp [Later, ga, a, A], by simp [Later, ga, a, A]⟩)
    (fun u => ⟨by simp [Later, gb, b, B], by simp [Later, gb, b, B]⟩) g
  exact this.1

/-- **Newton's time**: how much later a move takes us. It adds up. -/
def time : Sym N0 →* Multiplicative ℝ :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd ((g : Moves).val 0 4)) fun g g' => by
    rw [← ofAdd_add]
    exact congrArg _ (later_mul (sym_late g) (sym_late g')).2

/-- The time of a reading. -/
def reading (x : Sym N0 ⧸ time.ker) : ℝ := Multiplicative.toAdd (QuotientGroup.kerLift time x)

theorem reading_injective : Function.Injective reading := fun _ _ h =>
  QuotientGroup.kerLift_injective time h

theorem reading_continuous : Continuous reading := by
  refine QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp ?_
  show Continuous fun g : Sym N0 => (g : Moves).val 0 4
  exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 4

/-- Of three different numbers one is in the middle. -/
theorem middle {p q r : ℝ} (a : p ≠ q) (b : q ≠ r) (c : p ≠ r) :
    (|p - q| < |p - r| ∧ |q - r| < |p - r|) ∨ (|q - r| < |q - p| ∧ |r - p| < |q - p|) ∨
      (|r - p| < |r - q| ∧ |p - q| < |r - q|) := by
  rw [abs_sub_comm r p, abs_sub_comm q p, abs_sub_comm r q]
  rcases lt_or_gt_of_ne a with a | a <;> rcases lt_or_gt_of_ne b with b | b <;>
    rcases lt_or_gt_of_ne c with c | c <;>
    rcases abs_cases (p - q) with ⟨x, _⟩ | ⟨x, _⟩ <;> rcases abs_cases (q - r) with ⟨y, _⟩ | ⟨y, _⟩ <;>
    rcases abs_cases (p - r) with ⟨z, _⟩ | ⟨z, _⟩ <;> rw [x, y, z] <;>
    first
    | (exfalso; linarith)
    | (left; constructor <;> linarith)
    | (right; left; constructor <;> linarith)
    | (right; right; constructor <;> linarith)

/-- **With an infinite speed of light there is a line of readings.** -/
theorem line : time.ker ≠ ⊤ ∧ ∃ M : Sym N0 ⧸ time.ker → Sym N0 ⧸ time.ker → Sym N0 ⧸ time.ker → Prop,
    Line.Steady (· ≠ ·) M := by
  constructor
  · intro h
    have : gs N0 1 0 0 0 ∈ time.ker := by rw [h]; trivial
    have : (1 : ℝ) = 0 := by
      have := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp this)
      simp [time, gs, s, S] at this
    exact one_ne_zero this
  · refine ⟨Line.nearer fun x y => |reading x - reading y|, ?_⟩
    have st := Line.of_difference (fun x y : Sym N0 ⧸ time.ker => |reading x - reading y|)
      (((reading_continuous.comp continuous_fst).sub (reading_continuous.comp continuous_snd)).abs)
      (fun x y => abs_sub_comm _ _) (fun x y => abs_nonneg _)
      (fun x y w e => by rw [reading_injective (sub_eq_zero.mp (abs_eq_zero.mp e))]) ?_
    · have e : (fun x y : Sym N0 ⧸ time.ker => 0 < |reading x - reading y|) = (· ≠ ·) := by
        funext x y
        rw [abs_pos, sub_ne_zero, reading_injective.ne_iff]
      rwa [e] at st
    · intro x y w a b c
      rw [abs_pos, sub_ne_zero] at a b c
      exact middle a b c

/-- **And no other line.** If readings are in a line, two at the same time
    are the same reading. -/
theorem only_time {K : Subgroup (Sym N0)} {M : Sym N0 ⧸ K → Sym N0 ⧸ K → Sym N0 ⧸ K → Prop}
    (st : Line.Steady (· ≠ ·) M) : time.ker ≤ K := by
  obtain ⟨hs, hz, ha, hb⟩ := unseen st
  -- every move is a shift in time followed by one that is not seen
  let at_ : Sym N0 → Sym N0 := fun g => gs N0 (Multiplicative.toAdd (time g)) 0 0 0
  have norm := (inferInstance : (still (Sym N0) (Sym N0 ⧸ K)).Normal)
  have add : ∀ g g', at_ (g * g') = at_ g * at_ g' := fun g g' => Subtype.ext (by
    show s _ _ _ _ = s _ _ _ _ * s _ _ _ _
    rw [s_mul, map_mul, toAdd_mul]; simp only [add_zero])
  have one : at_ 1 = 1 := Subtype.ext (Units.ext (by
    show S _ 0 0 0 = 1
    rw [map_one, toAdd_one, S_zero]))
  let N := still (Sym N0) (Sym N0 ⧸ K)
  let P : Subgroup (Sym N0) :=
    { carrier := {g | (at_ g)⁻¹ * g ∈ N}
      one_mem' := by show (at_ 1)⁻¹ * 1 ∈ N; rw [one, inv_one, mul_one]; exact one_mem _
      mul_mem' := fun {g g'} hg hg' => by
        have h1 := norm.conj_mem _ hg (at_ g')⁻¹
        have h2 := mul_mem h1 hg'
        show (at_ (g * g'))⁻¹ * (g * g') ∈ N
        convert h2 using 1
        rw [add]; group
      inv_mem' := fun {g} hg => by
        have h1 := norm.conj_mem _ (inv_mem hg) (at_ g)
        show (at_ g⁻¹)⁻¹ * g⁻¹ ∈ N
        have : at_ g⁻¹ = (at_ g)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← add, inv_mul_cancel, one]
        convert h1 using 1
        rw [this]; group }
  have all : ∀ g, g ∈ P := all_of
    (fun t x y w => by
      show (at_ (gs N0 t x y w))⁻¹ * gs N0 t x y w ∈ N
      convert hs x y w using 1
      refine Subtype.ext ?_
      show (s t 0 0 0)⁻¹ * s t x y w = s 0 x y w
      rw [s_inv, s_mul]; simp)
    (fun θ => by
      have : at_ (gz N0 θ) = 1 := Subtype.ext (Units.ext S_zero)
      show (at_ (gz N0 θ))⁻¹ * gz N0 θ ∈ N
      rw [this, inv_one, one_mul]; exact hz θ)
    (fun θ => by
      have : at_ (ga N0 θ) = 1 := Subtype.ext (Units.ext S_zero)
      show (at_ (ga N0 θ))⁻¹ * ga N0 θ ∈ N
      rw [this, inv_one, one_mul]; exact ha θ)
    (fun u => by
      have : at_ (gb N0 u) = 1 := Subtype.ext (Units.ext S_zero)
      show (at_ (gb N0 u))⁻¹ * gb N0 u ∈ N
      rw [this, inv_one, one_mul]; exact hb u)
  intro g hg
  have h1 : (at_ g)⁻¹ * g ∈ still (Sym N0) (Sym N0 ⧸ K) := all g
  have : at_ g = 1 := Subtype.ext (Units.ext (by
    show S _ 0 0 0 = 1
    rw [MonoidHom.mem_ker.mp hg, toAdd_one, S_zero]))
  rw [this, inv_one, one_mul] at h1
  exact still_le h1

/-- **One time for everything is possible exactly when the speed of light
    is infinite.** The left side says that some of the moves change the
    reading and that the readings have a steady order. -/
theorem one_time_iff {ε : ℝ} (h : 0 ≤ ε) : (∃ K : Subgroup (Sym h), K ≠ ⊤ ∧
    ∃ M : Sym h ⧸ K → Sym h ⧸ K → Sym h ⧸ K → Prop, Line.Steady (· ≠ ·) M) ↔ ε = 0 := by
  constructor
  · rintro ⟨K, ne, M, st⟩
    by_contra e
    exact ne (relativity (lt_of_le_of_ne h (Ne.symm e)) st)
  · rintro rfl
    exact ⟨time.ker, line⟩

/-! ## Two quantum systems -/

variable {P Q : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]

/-- Changes that act on each part separately. -/
def apart (P Q : Type*) [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q] :
    Subgroup (Module.End ℂ (P ⊗[ℂ] Q))ˣ where
  carrier := {T | ∃ (p : (Module.End ℂ P)ˣ) (q : (Module.End ℂ Q)ˣ),
    T.val = TensorProduct.map p.val q.val ∧ T.inv = TensorProduct.map p.inv q.inv}
  one_mem' := ⟨1, 1, (TensorProduct.map_one).symm, (TensorProduct.map_one).symm⟩
  mul_mem' := by
    rintro S T ⟨p, q, h1, h2⟩ ⟨p', q', h3, h4⟩
    exact ⟨p * p', q * q', by rw [Units.val_mul, h1, h3, ← TensorProduct.map_mul]; rfl,
      by show T.inv * S.inv = _; rw [h2, h4, ← TensorProduct.map_mul]; rfl⟩
  inv_mem' := by
    rintro T ⟨p, q, h1, h2⟩
    exact ⟨p⁻¹, q⁻¹, h2, h1⟩

/-- **Two quantum systems in relativity.** The constraints say that the
    state of the two systems follows every shift, rotation and change of
    velocity. If the readings that can be told apart have a steady order,
    the systems never interact, and no two readings can be told apart. -/
theorem quantum {ε : ℝ} {h : 0 ≤ ε} (pos : 0 < ε) (U : Sym h →* (Module.End ℂ (P ⊗[ℂ] Q))ˣ)
    {M : Sym h ⧸ (apart P Q).comap U → Sym h ⧸ (apart P Q).comap U → Sym h ⧸ (apart P Q).comap U → Prop}
    (st : Line.Steady (· ≠ ·) M) (g : Sym h) : U g ∈ apart P Q := by
  have := relativity pos st
  have : g ∈ (apart P Q).comap U := by rw [this]; trivial
  exact this

#print axioms later_mul
#print axioms sym_late
#print axioms line
#print axioms only_time
#print axioms one_time_iff
#print axioms quantum
end Newton
