import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/- General covariance and the number of interactions. -/
namespace Spacetime
open Polynomial Module

/-- Functions on a region of an n-dimensional space, with coordinates `x i`
    and derivatives `d i` along them. -/
structure Region (k R : Type*) [Field k] [CommRing R] [Algebra k R] (n : ℕ) where
  d : Fin n → Derivation k R R
  x : Fin n → R
  dx : ∀ i j, d i (x j) = if i = j then 1 else 0

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
variable (C : Region k R n)

/-- The derivative of a function along a vector field. -/
def along (X : Fin n → R) (f : R) : R := ∑ i, X i * C.d i f

/-- The commutator of two vector fields. -/
def bracket (X Y : Fin n → R) : Fin n → R := fun i => along C X (Y i) - along C Y (X i)

theorem along_add (X : Fin n → R) (f g : R) : along C X (f + g) = along C X f + along C X g := by
  simp only [along, map_add, mul_add, Finset.sum_add_distrib]
theorem along_smul (X : Fin n → R) (c : k) (f : R) : along C X (c • f) = c • along C X f := by
  simp only [along, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]
theorem along_mul (X : Fin n → R) (f g : R) :
    along C X (f * g) = f * along C X g + g * along C X f := by
  simp only [along, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem along_x (X : Fin n → R) (j : Fin n) : along C X (C.x j) = X j := by
  simp [along, C.dx]
theorem add_along (X Y : Fin n → R) (f : R) : along C (X + Y) f = along C X f + along C Y f := by
  simp only [along, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem smul_along (X : Fin n → R) (g f : R) : along C (g • X) f = g * along C X f := by
  simp only [along, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
theorem csmul_along (X : Fin n → R) (c : k) (f : R) : along C (c • X) f = c • along C X f := by
  simp only [along, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]
theorem along_aeval (X : Fin n → R) (p : k[X]) (a : R) :
    along C X (aeval a p) = aeval a (derivative p) * along C X a := by
  simp only [along, Derivation.map_aeval, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `bracket X` as a linear map in the other argument, and the reverse. -/
def right (Y : Fin n → R) : (Fin n → R) →ₗ[k] (Fin n → R) where
  toFun X := bracket C X Y
  map_add' X X' := by
    funext i; simp only [bracket, add_along, along_add, Pi.add_apply]; ring
  map_smul' c X := by
    funext i
    simp only [bracket, csmul_along, Pi.smul_apply, along_smul, RingHom.id_apply, smul_sub]

theorem bracket_add (X Y Z : Fin n → R) : bracket C X (Y + Z) = bracket C X Y + bracket C X Z := by
  funext i; simp only [bracket, add_along, along_add, Pi.add_apply]; ring
theorem bracket_smul (X Y : Fin n → R) (c : k) : bracket C X (c • Y) = c • bracket C X Y := by
  funext i; simp only [bracket, csmul_along, Pi.smul_apply, along_smul, smul_sub]

/-- `bracket` is the commutator: first along Y and then along X, less the
    same in the other order. -/
theorem is_commutator (flat : ∀ i j f, C.d i (C.d j f) = C.d j (C.d i f)) (X Y : Fin n → R) (f : R) :
    along C (bracket C X Y) f = along C X (along C Y f) - along C Y (along C X f) := by
  have one : ∀ X Y : Fin n → R, along C X (along C Y f) =
      ∑ j, C.d j f * along C X (Y j) + ∑ j, ∑ i, Y j * (X i * C.d i (C.d j f)) := fun X Y => by
    rw [← Finset.sum_add_distrib, show along C X (along C Y f) = ∑ j, along C X (Y j * C.d j f) by
      simp only [along, map_sum, Finset.mul_sum]; exact Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [along_mul, add_comm]
    congr 1
    rw [along, Finset.mul_sum]
  have two : ∑ j, ∑ i, Y j * (X i * C.d i (C.d j f)) = ∑ j, ∑ i, X j * (Y i * C.d i (C.d j f)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [flat i j]; ring
  rw [one, one, two, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, along]
  exact Finset.sum_congr rfl fun i _ => by rw [bracket]; ring

/-- A linear set of vector fields that contains its commutators. -/
def Closed (L : Submodule k (Fin n → R)) : Prop := ∀ X ∈ L, ∀ Y ∈ L, bracket C X Y ∈ L

/-! ## A large closed set contains all multiples of some functions -/

/-- The functions whose every multiple of every vector field is in L. -/
def core (L : Submodule k (Fin n → R)) : Ideal R where
  carrier := {f | ∀ Y : Fin n → R, f • Y ∈ L}
  zero_mem' := fun Y => by rw [zero_smul]; exact L.zero_mem
  add_mem' := fun {f g} hf hg Y => by rw [add_smul]; exact L.add_mem (hf Y) (hg Y)
  smul_mem' := fun g f hf Y => by
    rw [smul_eq_mul, mul_comm, mul_smul]; exact hf (g • Y)

/-- Members of L whose commutator with every vector field is in L. -/
def inner (L : Submodule k (Fin n → R)) : Submodule k (Fin n → R) where
  carrier := {X | X ∈ L ∧ ∀ Y, bracket C X Y ∈ L}
  zero_mem' := ⟨L.zero_mem, fun Y => by
    rw [show bracket C 0 Y = right C Y 0 from rfl, map_zero]; exact L.zero_mem⟩
  add_mem' := fun {a b} ha hb => ⟨L.add_mem ha.1 hb.1, fun Y => by
    rw [show bracket C (a + b) Y = right C Y (a + b) from rfl, map_add]
    exact L.add_mem (ha.2 Y) (hb.2 Y)⟩
  smul_mem' := fun c a ha => ⟨L.smul_mem c ha.1, fun Y => by
    rw [show bracket C (c • a) Y = right C Y (c • a) from rfl, map_smul]
    exact L.smul_mem c (ha.2 Y)⟩

variable {C} {L : Submodule k (Fin n → R)}

/-- They too are large. -/
theorem inner_finite (cl : Closed C L) [FiniteDimensional k ((Fin n → R) ⧸ L)] :
    FiniteDimensional k ((Fin n → R) ⧸ inner C L) := by
  let b := Module.finBasis k ((Fin n → R) ⧸ L)
  choose Y hY using fun i => L.mkQ_surjective (b i)
  let φ : (Fin n → R) →ₗ[k] ((Fin n → R) ⧸ L) × (Fin (finrank k ((Fin n → R) ⧸ L)) → (Fin n → R) ⧸ L) :=
    L.mkQ.prod (LinearMap.pi fun i => L.mkQ ∘ₗ right C (Y i))
  have ker : LinearMap.ker φ = inner C L := by
    ext X
    simp only [φ, LinearMap.mem_ker, LinearMap.prod_apply, Pi.prod, Prod.mk_eq_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun Z => ?_⟩
      have h2 : ∀ i, bracket C X (Y i) ∈ L := fun i => by
        have := congrFun h2 i
        simpa [Submodule.Quotient.mk_eq_zero] using this
      have rest : Z - ∑ i, b.repr (L.mkQ Z) i • Y i ∈ L := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
        simp only [map_smul, hY]
        rw [b.sum_repr, sub_self]
      have sum : ∀ s : Finset (Fin (finrank k ((Fin n → R) ⧸ L))),
          bracket C X (∑ i ∈ s, b.repr (L.mkQ Z) i • Y i) ∈ L := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty =>
          have : bracket C X 0 = 0 := by
            have := bracket_smul C X 0 (0 : k)
            simpa using this
          rw [Finset.sum_empty, this]; exact L.zero_mem
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, bracket_add, bracket_smul]
          exact L.add_mem (L.smul_mem _ (h2 a)) ih
      have := L.add_mem (sum Finset.univ) (cl X h1 _ rest)
      rwa [← bracket_add, add_sub_cancel] at this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, funext fun i => ?_⟩
      simpa [Submodule.Quotient.mk_eq_zero] using h2 (Y i)
  rw [← ker]
  exact LinearEquiv.finiteDimensional φ.quotKerEquivRange.symm

/-- The identity behind the theorem. If X and fX are inner, the square of
    the derivative of f along X is in the core. -/
theorem square [CharZero k] {X : Fin n → R} {f : R} (h1 : X ∈ inner C L) (h2 : f • X ∈ inner C L) :
    along C X f * along C X f ∈ core L := by
  have key : ∀ (g : R) (Y : Fin n → R), (g * along C Y f) • X + (g * along C X f) • Y ∈ L := by
    intro g Y
    have := L.sub_mem (h1.2 ((f * g) • Y)) (h2.2 (g • Y))
    convert this using 1
    funext i
    simp only [bracket, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, along_mul, smul_along]
    ring
  have self : ∀ g : R, (g * along C X f) • X ∈ L := by
    intro g
    have h := key g X
    rw [← two_smul k] at h
    have := L.smul_mem (2⁻¹ : k) h
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
  intro Y
  have h := L.sub_mem (key (along C X f) Y) (self (along C Y f))
  convert h using 1
  rw [mul_comm (along C Y f) (along C X f)]; abel

/-- Some nonzero polynomial in each coordinate is in the core. -/
theorem small [CharZero k] (cl : Closed C L) [FiniteDimensional k ((Fin n → R) ⧸ L)] (i : Fin n) :
    ∃ q : k[X], q ≠ 0 ∧ aeval (C.x i) q ∈ core L := by
  have := inner_finite cl
  let e : R →ₗ[k] (Fin n → R) := LinearMap.single k (fun _ => R) i
  let ψ : k[X] →ₗ[k] ((Fin n → R) ⧸ inner C L) × ((Fin n → R) ⧸ inner C L) :=
    ((inner C L).mkQ ∘ₗ e ∘ₗ (aeval (C.x i)).toLinearMap).prod
      ((inner C L).mkQ ∘ₗ e ∘ₗ (aeval (C.x i)).toLinearMap ∘ₗ LinearMap.mulLeft k X)
  have : ¬ Function.Injective ψ := fun inj =>
    Polynomial.not_finite (Module.Finite.of_injective ψ inj)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at this
  push_neg at this
  obtain ⟨u, hu, u0⟩ := this
  have h : e (aeval (C.x i) u) ∈ inner C L ∧ C.x i • e (aeval (C.x i) u) ∈ inner C L := by
    simp only [ψ, LinearMap.mem_ker, LinearMap.prod_apply, Pi.prod, Prod.mk_eq_zero,
      LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hu
    refine ⟨hu.1, ?_⟩
    convert hu.2 using 1
    funext j
    simp only [e, LinearMap.single_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, map_mul, aeval_X,
      Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  refine ⟨u * u, mul_self_ne_zero.mpr u0, ?_⟩
  have := square h.1 h.2
  rw [along_x] at this
  simpa [e] using this

/-- L leaves its core alone. -/
theorem stable (cl : Closed C L) {X : Fin n → R} (hX : X ∈ L) {f : R} (hf : f ∈ core L) :
    along C X f ∈ core L := by
  intro Y
  have := L.sub_mem (cl X hX _ (hf Y)) (hf (bracket C X Y))
  convert this using 1
  funext i
  simp only [bracket, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, along_mul, smul_along]
  ring

/-- **The members of L all vanish somewhere.** At a zero of the core, every
    member of L is zero. -/
theorem vanish [CharZero k] (cl : Closed C L) [FiniteDimensional k ((Fin n → R) ⧸ L)]
    {P : Ideal R} (prime : P.IsPrime) (sub : core L ≤ P) {X : Fin n → R} (hX : X ∈ L) (i : Fin n) :
    X i ∈ P := by
  by_contra no
  obtain ⟨q, q0, hq⟩ := small cl i
  -- take a polynomial of least degree in the coordinate that some function off P brings into the core
  let good : ℕ → Prop := fun d => ∃ p : k[X], p ≠ 0 ∧ p.natDegree = d ∧
    ∃ s ∉ P, s * aeval (C.x i) p ∈ core L
  have ex : ∃ d, good d := ⟨_, q, q0, rfl, 1, fun h => prime.ne_top ((Ideal.eq_top_iff_one P).mpr h),
    by rwa [one_mul]⟩
  classical
  obtain ⟨p, p0, deg, s, hs, hp⟩ := Nat.find_spec ex
  by_cases d0 : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero d0] at hp p0
    have c0 : p.coeff 0 ≠ 0 := fun h => p0 (by rw [h, map_zero])
    apply hs
    have := sub hp
    rw [aeval_C] at this
    have := P.mul_mem_right (algebraMap k R (p.coeff 0)⁻¹) this
    rwa [mul_assoc, ← map_mul, mul_inv_cancel₀ c0, map_one, mul_one] at this
  · refine Nat.find_min ex (m := (derivative p).natDegree) ?_ ⟨derivative p, ?_, rfl, s * s * X i, ?_, ?_⟩
    · rw [← deg]; exact natDegree_derivative_lt d0
    · intro h; exact d0 (natDegree_eq_zero_of_derivative_eq_zero h)
    · intro h
      rcases prime.mem_or_mem h with h | h
      · rcases prime.mem_or_mem h with h | h <;> exact hs h
      · exact no h
    · have h1 := (core L).mul_mem_left s (stable cl hX hp)
      rw [along_mul, along_aeval, along_x] at h1
      have h2 := (core L).mul_mem_left (along C X s) hp
      convert (core L).sub_mem h1 h2 using 1
      ring

/-! ## The least number, and when it is reached -/

theorem finrank_onto {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k V] {g : V →ₗ[k] W} (h : Function.Surjective g) : finrank k W ≤ finrank k V := by
  have := LinearMap.finrank_range_le g
  rwa [LinearMap.range_eq_top.mpr h, finrank_top] at this

/-- Vector fields with values in P. -/
def vanishing (k : Type*) [Field k] [Algebra k R] (n : ℕ) (P : Ideal R) : Submodule k (Fin n → R) where
  carrier := {X | ∀ i, X i ∈ P}
  zero_mem' := fun _ => P.zero_mem
  add_mem' := fun ha hb i => P.add_mem (ha i) (hb i)
  smul_mem' := fun c X h i => by
    rw [Pi.smul_apply, Algebra.smul_def]; exact P.mul_mem_left _ (h i)

/-- Values at a zero, one for each direction. -/
def values (k : Type*) [Field k] [Algebra k R] (n : ℕ) (P : Ideal R) :
    (Fin n → R) →ₗ[k] (Fin n → R ⧸ P) :=
  LinearMap.pi fun i => (Ideal.Quotient.mkₐ k P).toLinearMap ∘ₗ LinearMap.proj i

theorem values_surjective (P : Ideal R) : Function.Surjective (values k n P) := fun v => by
  choose X hX using fun i => Ideal.Quotient.mk_surjective (v i)
  exact ⟨X, funext hX⟩

theorem values_ker (P : Ideal R) : LinearMap.ker (values k n P) = vanishing k n P := by
  ext X
  simp only [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Ideal.Quotient.eq_zero_iff_mem

theorem zero_of_core [CharZero k] (cl : Closed C L) [FiniteDimensional k ((Fin n → R) ⧸ L)] (h : L ≠ ⊤) :
    ∃ P : Ideal R, P.IsMaximal ∧ L ≤ vanishing k n P := by
  have : core L ≠ ⊤ := fun e => h <| by
    rw [Submodule.eq_top_iff']
    intro Y
    have := (Ideal.eq_top_iff_one _).mp e Y
    rwa [one_smul] at this
  obtain ⟨P, max, sub⟩ := Ideal.exists_le_maximal _ this
  exact ⟨P, max, fun X hX i => vanish cl max.isPrime sub hX i⟩

/-- **At least n.** In n dimensions a closed set of vector fields that is
    not everything misses at least n independent ones. -/
theorem least [CharZero k] (cl : Closed C L) (h : L ≠ ⊤) :
    (n : Cardinal) ≤ Module.rank k ((Fin n → R) ⧸ L) := by
  by_cases fin : FiniteDimensional k ((Fin n → R) ⧸ L)
  · obtain ⟨P, max, sub⟩ := zero_of_core cl h
    have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial max.ne_top
    let g : ((Fin n → R) ⧸ L) →ₗ[k] (Fin n → R ⧸ P) :=
      L.liftQ (values k n P) (by rw [values_ker]; exact sub)
    have sg : Function.Surjective g := fun v => by
      obtain ⟨X, hX⟩ := values_surjective (k := k) P v
      exact ⟨L.mkQ X, hX⟩
    have f1 : FiniteDimensional k (Fin n → R ⧸ P) := Module.Finite.of_surjective g sg
    have f2 : n ≤ finrank k (Fin n → R ⧸ P) := by
      let c : (Fin n → k) →ₗ[k] (Fin n → R ⧸ P) :=
        LinearMap.pi fun i => (Algebra.linearMap k (R ⧸ P)) ∘ₗ LinearMap.proj i
      have ic : Function.Injective c := fun a b hab => funext fun i =>
        (algebraMap k (R ⧸ P)).injective (congrFun hab i)
      simpa using LinearMap.finrank_le_finrank_of_injective ic
    have := f2.trans (finrank_onto sg)
    rw [← finrank_eq_rank]; exact_mod_cast this
  · have := (not_iff_not.mpr (Module.rank_lt_aleph0_iff (R := k) (M := (Fin n → R) ⧸ L))).mpr fin
    exact (Cardinal.nat_lt_aleph0 n).le.trans (not_lt.mp this)

/-- **Exactly n: the closed set is that of one point.** A point is a rule
    that gives every function a value and respects sums and products. The
    members of L are the vector fields that are zero there. -/
theorem point [CharZero k] (cl : Closed C L) (pos : 0 < n) (h : finrank k ((Fin n → R) ⧸ L) = n) :
    ∃ p : R →ₐ[k] k, ∀ X, X ∈ L ↔ ∀ i, p (X i) = 0 := by
  have fin : FiniteDimensional k ((Fin n → R) ⧸ L) := Module.finite_of_finrank_pos (by omega)
  have ne : L ≠ ⊤ := by
    rintro rfl
    have : finrank k ((Fin n → R) ⧸ (⊤ : Submodule k (Fin n → R))) = 0 := finrank_zero_of_subsingleton
    omega
  obtain ⟨P, max, sub⟩ := zero_of_core cl ne
  have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial max.ne_top
  let g : ((Fin n → R) ⧸ L) →ₗ[k] (Fin n → R ⧸ P) :=
    L.liftQ (values k n P) (by rw [values_ker]; exact sub)
  have sg : Function.Surjective g := fun v => by
    obtain ⟨X, hX⟩ := values_surjective (k := k) P v
    exact ⟨L.mkQ X, hX⟩
  have f1 : FiniteDimensional k (Fin n → R ⧸ P) := Module.Finite.of_surjective g sg
  have f0 : FiniteDimensional k (R ⧸ P) :=
    Module.Finite.of_surjective (LinearMap.proj (R := k) (φ := fun _ : Fin n => R ⧸ P) ⟨0, pos⟩)
      (LinearMap.proj_surjective _)
  have le := finrank_onto sg
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h] at le
  have ge : 0 < finrank k (R ⧸ P) := Module.finrank_pos
  have one : finrank k (R ⧸ P) = 1 := by nlinarith
  have bij : Function.Bijective (algebraMap k (R ⧸ P)) := by
    refine ⟨(algebraMap k (R ⧸ P)).injective, ?_⟩
    have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Algebra.linearMap k (R ⧸ P)) (by rw [Module.finrank_self, one])).mp
      (algebraMap k (R ⧸ P)).injective
    exact this
  let e : k ≃ₐ[k] (R ⧸ P) := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ P)) bij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k P), fun X => ?_⟩
  have zero : ∀ f : R, (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k P)) f = 0 ↔ f ∈ P := fun f => by
    show e.symm (Ideal.Quotient.mk P f) = 0 ↔ _
    rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  simp only [zero]
  constructor
  · exact fun hX => sub hX
  · intro hX
    have inj : Function.Injective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [h, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        one, mul_one])).mpr sg
    have : g (L.mkQ X) = 0 := by
      show values k n P X = 0
      rw [← LinearMap.mem_ker, values_ker]; exact hX
    have := (map_eq_zero_iff g inj).mp this
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

/-- The vector fields that are zero at a point are closed, and n in number are missing. -/
theorem stay (C : Region k R n) (p : R →ₐ[k] k) : Closed C (vanishing k n (RingHom.ker p)) ∧
    finrank k ((Fin n → R) ⧸ vanishing k n (RingHom.ker p)) = n := by
  have ker : ∀ f, f ∈ RingHom.ker p ↔ p f = 0 := fun f => RingHom.mem_ker
  refine ⟨fun X hX Y hY i => ?_, ?_⟩
  · have z : ∀ Z ∈ vanishing k n (RingHom.ker p), ∀ f, p (along C Z f) = 0 := fun Z hZ f => by
      rw [along, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_mul, (ker _).mp (hZ j), zero_mul]
    rw [ker, bracket, map_sub, z X hX, z Y hY, sub_zero]
  · let g : (Fin n → R) →ₗ[k] (Fin n → k) := LinearMap.pi fun i => p.toLinearMap ∘ₗ LinearMap.proj i
    have sg : Function.Surjective g := fun v => ⟨fun i => algebraMap k R (v i), funext fun i => by
      show p (algebraMap k R (v i)) = v i
      rw [AlgHom.commutes]; rfl⟩
    have kg : LinearMap.ker g = vanishing k n (RingHom.ker p) := by
      ext X
      simp only [LinearMap.mem_ker, funext_iff]
      exact forall_congr' fun i => (ker _).symm
    rw [← kg, (g.quotKerEquivOfSurjective sg).finrank_eq, finrank_fin_fun]

#print axioms is_commutator
#print axioms inner_finite
#print axioms square
#print axioms small
#print axioms stable
#print axioms vanish
#print axioms zero_of_core
#print axioms least
#print axioms point
#print axioms stay
end Spacetime
