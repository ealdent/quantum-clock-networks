import Later
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/- Enough motions that keep an order make its cone round. -/
namespace Round
open Matrix Set Later

/-- One for each pair of different differences. -/
abbrev Pairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

theorem pairs_succ (m : ℕ) : Fintype.card (Pairs (m + 1)) = m + Fintype.card (Pairs m) := by
  simp only [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [Fin.succ_pos]

/-- The number of pairs is n(n-1)/2. -/
theorem pairs (n : ℕ) : Fintype.card (Pairs n) * 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [pairs_succ, add_mul, ih, Nat.add_sub_cancel]
    cases m with
    | zero => rfl
    | succ k => rw [Nat.add_sub_cancel]; ring

section counting
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W]
  [FiniteDimensional ℝ W]

/-- A set of motions together with the rescalings. -/
def wider (S : Submodule ℝ (V →ₗ[ℝ] V)) (Θ : (V →ₗ[ℝ] V) →ₗ[ℝ] W) : (S × ℝ) →ₗ[ℝ] W :=
  Θ ∘ₗ (S.subtype.coprod (LinearMap.toSpanSingleton ℝ (V →ₗ[ℝ] V) LinearMap.id))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem wider_apply (S : Submodule ℝ (V →ₗ[ℝ] V)) (Θ : (V →ₗ[ℝ] V) →ₗ[ℝ] W) (A : S) (r : ℝ) :
    wider S Θ (A, r) = Θ ((A : V →ₗ[ℝ] V) + r • LinearMap.id) := by simp [wider]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem wider_inj (S : Submodule ℝ (V →ₗ[ℝ] V)) (Θ : (V →ₗ[ℝ] V) →ₗ[ℝ] W)
    (inj : ∀ A ∈ S, ∀ r : ℝ, Θ (A + r • LinearMap.id) = 0 → A = 0 ∧ r = 0) :
    Function.Injective (wider S Θ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨A, r⟩ h
  rw [wider_apply] at h
  obtain ⟨a, b⟩ := inj A A.2 r h
  exact Prod.ext (Subtype.ext a) b

/-- **Counting.** If some readings of the motions, and of the motions with a
    rescaling, leave nothing out, there are more readings than motions. -/
theorem fits (S : Submodule ℝ (V →ₗ[ℝ] V)) (Θ : (V →ₗ[ℝ] V) →ₗ[ℝ] W)
    (inj : ∀ A ∈ S, ∀ r : ℝ, Θ (A + r • LinearMap.id) = 0 → A = 0 ∧ r = 0) :
    Module.finrank ℝ S + 1 ≤ Module.finrank ℝ W := by
  have := LinearMap.finrank_le_finrank_of_injective (wider_inj S Θ inj)
  rwa [Module.finrank_prod, Module.finrank_self] at this

/-- If there is only one more, every value of the readings occurs. -/
theorem fill (S : Submodule ℝ (V →ₗ[ℝ] V)) (Θ : (V →ₗ[ℝ] V) →ₗ[ℝ] W)
    (count : Module.finrank ℝ W ≤ Module.finrank ℝ S + 1)
    (inj : ∀ A ∈ S, ∀ r : ℝ, Θ (A + r • LinearMap.id) = 0 → A = 0 ∧ r = 0) (w : W) :
    ∃ A ∈ S, ∃ r : ℝ, Θ (A + r • LinearMap.id) = w := by
  have dim : Module.finrank ℝ (S × ℝ) = Module.finrank ℝ W := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective (wider_inj S Θ inj)) ?_
    rwa [Module.finrank_prod, Module.finrank_self]
  obtain ⟨⟨A, r⟩, h⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp (wider_inj S Θ inj) w
  exact ⟨A, A.2, r, by rw [← wider_apply S Θ, h]⟩

omit [FiniteDimensional ℝ V] in
/-- Without a pure rescaling among them, motions are not undone by one. -/
theorem unscaled (S : Submodule ℝ (V →ₗ[ℝ] V)) (pure : LinearMap.id ∉ S) {A : V →ₗ[ℝ] V} (hA : A ∈ S) {r : ℝ}
    (zero : A + r • LinearMap.id = 0) : A = 0 ∧ r = 0 := by
  have r0 : r = 0 := by
    by_contra ne
    refine pure ?_
    have : LinearMap.id = (-r⁻¹) • A := by
      rw [eq_neg_of_add_eq_zero_left zero, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ ne, one_smul]
    rw [this]
    exact S.smul_mem _ hA
  subst r0
  exact ⟨by simpa using zero, rfl⟩
end counting

/-- The point with first coordinate t and the others y. -/
abbrev pt {m : ℕ} (t : ℝ) (y : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.cons t y

theorem pt_dot {m : ℕ} (t s : ℝ) (y z : Fin m → ℝ) : pt t y ⬝ᵥ pt s z = t * s + y ⬝ᵥ z := by
  simp [dotProduct, Fin.sum_univ_succ]

theorem pt_add {m : ℕ} (t s : ℝ) (y z : Fin m → ℝ) : pt t y + pt s z = pt (t + s) (y + z) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem pt_smul {m : ℕ} (r t : ℝ) (y : Fin m → ℝ) : r • pt t y = pt (r * t) (r • y) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem pt_neg {m : ℕ} (t : ℝ) (y : Fin m → ℝ) : -pt t y = pt (-t) (-y) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem pt_first {m : ℕ} : (Pi.single 0 1 : Fin (m + 1) → ℝ) = pt 1 0 := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem pt_self {m : ℕ} (x : Fin (m + 1) → ℝ) : pt (x 0) (Fin.tail x) = x := Fin.cons_self_tail x

theorem pt_cont {m : ℕ} {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → Fin m → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => pt (f x) (g x) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hf
  · simpa using (continuous_apply j).comp hg

/-- The quarter turn from y towards z. -/
noncomputable def spin {m : ℕ} (y z : Fin m → ℝ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun x := (y ⬝ᵥ y)⁻¹ • ((pt 0 y ⬝ᵥ x) • pt 0 z - (pt 0 z ⬝ᵥ x) • pt 0 y)
  map_add' a b := by simp only [dotProduct_add]; module
  map_smul' r a := by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]; module

theorem spin_apply {m : ℕ} (y z : Fin m → ℝ) (x : Fin (m + 1) → ℝ) :
    spin y z x = (y ⬝ᵥ y)⁻¹ • ((pt 0 y ⬝ᵥ x) • pt 0 z - (pt 0 z ⬝ᵥ x) • pt 0 y) := rfl

/-- Antisymmetric motions that fix the first axis are given by one number for
    each pair of the other axes. -/
theorem nothing {m : ℕ} (M : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) (fix : M (Pi.single 0 1) = 0)
    (skew : ∀ x y, M x ⬝ᵥ y + x ⬝ᵥ M y = 0)
    (low : ∀ p : Pairs m, M (Pi.single p.1.2.succ 1) p.1.1.succ = 0) : M = 0 := by
  have sk : ∀ i j, M (Pi.single i 1) j = -M (Pi.single j 1) i := fun i j => by
    have := skew (Pi.single i 1) (Pi.single j 1)
    rw [dotProduct_single, single_dotProduct] at this
    linarith
  have z : ∀ j i, M (Pi.single j 1) i = 0 := fun j i => by
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [fix]; rfl
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [sk, fix]; simp
    rcases lt_trichotomy i j with h | h | h
    · exact low ⟨(i, j), h⟩
    · subst h; linarith [sk i.succ i.succ]
    · rw [sk, low ⟨(j, i), h⟩, neg_zero]
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  funext i
  exact z j i

variable {m : ℕ} {C : Set (Fin (m + 1) → ℝ)}

/-- What a motion does to the first axis, and one number for each pair of
    the others. -/
def reading (m : ℕ) : ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) →ₗ[ℝ] ((Fin (m + 1) → ℝ) × (Pairs m → ℝ)) where
  toFun A := (A (Pi.single 0 1), fun p => A (Pi.single p.1.2.succ 1) p.1.1.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In the coordinates of the order these readings leave nothing out. -/
theorem reading_inj (O : Order C)
    (frame : ∀ A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ), Keeps A C → A (Pi.single 0 1) = 0 →
      ∀ x y, A x ⬝ᵥ y + x ⬝ᵥ A y = 0)
    (S : Submodule ℝ ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))) (keep : ∀ A ∈ S, Keeps A C)
    (pure : LinearMap.id ∉ S) : ∀ A ∈ S, ∀ r : ℝ, reading m (A + r • LinearMap.id) = 0 → A = 0 ∧ r = 0 :=
  fun A hA r h => by
    have fix : (A + r • LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) (Pi.single 0 1) = 0 :=
      congrArg Prod.fst h
    exact unscaled S pure hA
      (nothing _ fix (frame _ ((keep A hA).rescale O r) fix) fun p => congrFun (congrArg Prod.snd h) p)

/-- **At most one motion for each pair of differences.** -/
theorem most (O : Order C)
    (frame : ∀ A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ), Keeps A C → A (Pi.single 0 1) = 0 →
      ∀ x y, A x ⬝ᵥ y + x ⬝ᵥ A y = 0)
    (S : Submodule ℝ ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))) (keep : ∀ A ∈ S, Keeps A C)
    (pure : LinearMap.id ∉ S) : Module.finrank ℝ S ≤ Fintype.card (Pairs (m + 1)) := by
  have := fits S (reading m) (reading_inj O frame S keep pure)
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at this
  rw [pairs_succ]
  omega

/-- **Every rotation is there** if there are as many as possible. -/
theorem spins (O : Order C)
    (frame : ∀ A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ), Keeps A C → A (Pi.single 0 1) = 0 →
      ∀ x y, A x ⬝ᵥ y + x ⬝ᵥ A y = 0)
    (S : Submodule ℝ ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))) (keep : ∀ A ∈ S, Keeps A C)
    (pure : LinearMap.id ∉ S) (count : Fintype.card (Pairs (m + 1)) ≤ Module.finrank ℝ S)
    (y z : Fin m → ℝ) : Keeps (spin y z) C := by
  obtain ⟨A, hA, r, h⟩ := fill S (reading m)
    (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]
      rw [pairs_succ] at count
      omega)
    (reading_inj O frame S keep pure) (reading m (spin y z))
  have fixK : spin y z (Pi.single 0 1) = 0 := by
    rw [spin_apply, pt_first, pt_dot, pt_dot]; simp
  have fix : (A + r • LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) (Pi.single 0 1) = 0 := (congrArg Prod.fst h).trans fixK
  have kp := (keep A hA).rescale O r
  have sk := frame _ kp fix
  have e : A + r • LinearMap.id - spin y z = 0 := by
    refine nothing _ (by rw [LinearMap.sub_apply, fix, fixK, sub_zero]) (fun a b => ?_) (fun p => ?_)
    · have h1 := sk a b
      have h2 : spin y z a ⬝ᵥ b + a ⬝ᵥ spin y z b = 0 := by
        rw [spin_apply, spin_apply]
        simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, smul_eq_mul]
        rw [dotProduct_comm a (pt 0 z), dotProduct_comm a (pt 0 y)]
        ring
      simp only [LinearMap.sub_apply, sub_dotProduct, dotProduct_sub]
      linarith
    · have := congrFun (congrArg Prod.snd h) p
      exact sub_eq_zero.mpr this
  rwa [sub_eq_zero.mp e] at kp

/-- A quarter turn takes a later direction to a later direction. -/
theorem quarter {y z : Fin m → ℝ} (K : Keeps (spin y z) C) (perp : y ⬝ᵥ z = 0) (same : z ⬝ᵥ z = y ⬝ᵥ y)
    (y0 : y ⬝ᵥ y ≠ 0) {t : ℝ} (h : pt t y ∈ C) : pt t z ∈ C := by
  have d : ∀ s, HasDerivAt (fun s => Real.cos s • pt 0 y + Real.sin s • pt 0 z + pt t (0 : Fin m → ℝ))
      (spin y z (Real.cos s • pt 0 y + Real.sin s • pt 0 z + pt t 0)) s := fun s => by
    refine ((((Real.hasDerivAt_cos s).smul_const (pt 0 y)).add
      ((Real.hasDerivAt_sin s).smul_const (pt 0 z))).add_const _).congr_deriv ?_
    rw [spin_apply]
    simp only [dotProduct_add, dotProduct_smul, pt_dot, smul_eq_mul, dotProduct_comm z y, perp, same,
      dotProduct_zero]
    rw [show 0 * 0 + y ⬝ᵥ y = y ⬝ᵥ y by ring, show (0 : ℝ) * 0 + 0 = 0 by ring, show 0 * t + (0 : ℝ) = 0 by ring,
      smul_sub, smul_smul, smul_smul,
      show (y ⬝ᵥ y)⁻¹ * (Real.cos s * y ⬝ᵥ y + Real.sin s * 0 + 0) = Real.cos s by field_simp; ring,
      show (y ⬝ᵥ y)⁻¹ * (Real.cos s * 0 + Real.sin s * y ⬝ᵥ y + 0) = Real.sin s by field_simp; ring]
    module
  have := K _ d (by simpa [pt_add] using h) (Real.pi / 2)
  simpa [pt_add] using this

/-- With three directions or more there is one across any two. -/
theorem across (three : 3 ≤ m) (y w : Fin m → ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ∃ z : Fin m → ℝ, y ⬝ᵥ z = 0 ∧ w ⬝ᵥ z = 0 ∧ z ⬝ᵥ z = q := by
  let f : (Fin m → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun z => (y ⬝ᵥ z, w ⬝ᵥ z)
      map_add' := fun a b => by simp [dotProduct_add]
      map_smul' := fun r a => by simp [dotProduct_smul] }
  have ker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega)
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  have hv' : f v = 0 := hv
  have a : y ⬝ᵥ v = 0 := congrArg Prod.fst hv'
  have b : w ⬝ᵥ v = 0 := congrArg Prod.snd hv'
  have pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun e => v0 (dotProduct_self_eq_zero.mp e.symm)
  refine ⟨√(q / v ⬝ᵥ v) • v, by rw [dotProduct_smul, a, smul_zero], by rw [dotProduct_smul, b, smul_zero], ?_⟩
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  field_simp

theorem squares {m : ℕ} (y : Fin m → ℝ) : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Only the size of the other coordinates matters. -/
theorem size (three : 3 ≤ m) (spinning : ∀ y z : Fin m → ℝ, Keeps (spin y z) C) {t : ℝ} {y w : Fin m → ℝ}
    (e : w ⬝ᵥ w = y ⬝ᵥ y) (h : pt t y ∈ C) : pt t w ∈ C := by
  by_cases y0 : y ⬝ᵥ y = 0
  · rwa [dotProduct_self_eq_zero.mp (e.trans y0), ← dotProduct_self_eq_zero.mp y0]
  obtain ⟨z, h1, h2, h3⟩ := across three y w (squares y)
  exact quarter (spinning z w) (by rw [dotProduct_comm, h2]) (by rw [e, h3]) (by rwa [h3])
    (quarter (spinning y z) h1 h3 y0 h)

/-- **The cone is round.** If the order is kept by as many motions as there
    are pairs of differences, none a pure rescaling, then in the right
    coordinates x is later exactly when the size of its other coordinates is
    at most a fixed multiple of its first. -/
theorem round (three : 3 ≤ m) (O : Order C) (mid : Pi.single 0 1 ∈ interior C)
    (spinning : ∀ y z : Fin m → ℝ, Keeps (spin y z) C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t y, pt t y ∈ C ↔ 0 ≤ t ∧ y ⬝ᵥ y ≤ (ρ * t) ^ 2 := by
  have one : pt 1 0 ∈ C := by rw [← pt_first]; exact interior_subset mid
  have turn : ∀ t (y w : Fin m → ℝ), w ⬝ᵥ w = y ⬝ᵥ y → pt t y ∈ C → pt t w ∈ C := fun _ _ _ e h =>
    size three spinning e h
  have neg : ∀ t (y : Fin m → ℝ), pt t y ∈ C → pt t (-y) ∈ C := fun t y => turn t y _ (by simp)
  have fwd : ∀ t (y : Fin m → ℝ), pt t y ∈ C → 0 ≤ t := fun t y h => by
    by_contra lt
    push_neg at lt
    have h1 := O.add _ h _ (neg t y h)
    rw [pt_add, add_neg_cancel] at h1
    have h2 := O.scale (-(t + t)) (by linarith) _ one
    rw [pt_smul, smul_zero, mul_one] at h2
    have := O.noloop _ h1 (by rwa [pt_neg, neg_zero])
    have := congrFun this 0
    simp at this
    linarith
  have flat : ∀ y : Fin m → ℝ, pt 0 y ∈ C → y = 0 := fun y h => by
    have := O.noloop _ h (by rw [pt_neg, neg_zero]; exact neg 0 y h)
    funext i
    simpa using congrFun this i.succ
  let u : Fin m → ℝ := Pi.single ⟨0, by omega⟩ 1
  have uu : u ⬝ᵥ u = 1 := by simp [u]
  let R : Set ℝ := {r | 0 ≤ r ∧ pt 1 (r • u) ∈ C}
  have closedR : IsClosed R := isClosed_Ici.inter
    (O.closed.preimage (pt_cont continuous_const (continuous_id.smul continuous_const)))
  have zeroR : (0 : ℝ) ∈ R := ⟨le_rfl, by rwa [zero_smul]⟩
  have posR : ∃ r ∈ R, 0 < r := by
    have op : IsOpen ((fun r : ℝ => pt 1 (r • u)) ⁻¹' interior C) :=
      isOpen_interior.preimage (pt_cont continuous_const (continuous_id.smul continuous_const))
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp op 0 (by
      show pt 1 ((0 : ℝ) • u) ∈ interior C
      rwa [zero_smul, ← pt_first])
    refine ⟨ε / 2, ⟨by positivity, interior_subset (hε ?_)⟩, by positivity⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  have bddR : BddAbove R := by
    have op : IsOpen ((fun s : ℝ => pt s u) ⁻¹' Cᶜ) :=
      O.closed.isOpen_compl.preimage (pt_cont continuous_id continuous_const)
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp op 0 (fun h => by
      have := flat u h
      rw [this, dotProduct_zero] at uu
      exact zero_ne_one uu)
    refine ⟨ε⁻¹, fun r hr => ?_⟩
    by_contra lt
    push_neg at lt
    have r0 : 0 < r := lt_trans (by positivity) lt
    have h1 := O.scale r⁻¹ (by positivity) _ hr.2
    rw [pt_smul, smul_smul, inv_mul_cancel₀ r0.ne', one_smul, mul_one] at h1
    refine hε ?_ h1
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact inv_lt_of_inv_lt₀ ε0 lt
  have mem := closedR.csSup_mem ⟨0, zeroR⟩ bddR
  set ρ := sSup R with hρ
  have top : ∀ r ∈ R, r ≤ ρ := fun r hr => le_csSup bddR hr
  have ρ0 : 0 < ρ := by obtain ⟨r, hr, r0⟩ := posR; exact r0.trans_le (top r hr)
  have down : ∀ r, 0 ≤ r → r ≤ ρ → r ∈ R := fun r r0 h => ⟨r0, by
    have h1 := O.scale (r / ρ) (by positivity) _ mem.2
    have h2 := O.scale (1 - r / ρ) (sub_nonneg.mpr ((div_le_one ρ0).mpr h)) _ one
    have h3 := O.add _ h1 _ h2
    rwa [pt_smul, pt_smul, pt_add, smul_smul, smul_zero, add_zero, div_mul_cancel₀ _ ρ0.ne', mul_one, mul_one,
      add_sub_cancel] at h3⟩
  have measure : ∀ y : Fin m → ℝ, pt 1 y ∈ C ↔ √(y ⬝ᵥ y) ∈ R := fun y => by
    have e : (√(y ⬝ᵥ y) • u) ⬝ᵥ (√(y ⬝ᵥ y) • u) = y ⬝ᵥ y := by
      rw [dotProduct_smul, smul_dotProduct, uu, smul_eq_mul, smul_eq_mul, mul_one, Real.mul_self_sqrt (squares y)]
    exact ⟨fun h => ⟨Real.sqrt_nonneg _, turn 1 y _ e h⟩, fun h => turn 1 _ y e.symm h.2⟩
  have sized : ∀ y : Fin m → ℝ, pt 1 y ∈ C ↔ y ⬝ᵥ y ≤ ρ ^ 2 := fun y => by
    rw [measure, ← Real.sqrt_le_left ρ0.le]
    exact ⟨top _, down _ (Real.sqrt_nonneg _)⟩
  refine ⟨ρ, ρ0, fun t y => ⟨fun h => ?_, fun ⟨t0, h⟩ => ?_⟩⟩
  · have t0 := fwd t y h
    refine ⟨t0, ?_⟩
    rcases t0.eq_or_lt with e | t0
    · subst e
      rw [flat y h]; simp
    · have h1 := O.scale t⁻¹ (by positivity) _ h
      rw [pt_smul, inv_mul_cancel₀ t0.ne', sized, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
      calc y ⬝ᵥ y = t ^ 2 * (t⁻¹ * (t⁻¹ * y ⬝ᵥ y)) := by field_simp
        _ ≤ t ^ 2 * ρ ^ 2 := h2
        _ = (ρ * t) ^ 2 := by ring
  · rcases t0.eq_or_lt with e | t0
    · subst e
      have : y = 0 := dotProduct_self_eq_zero.mp (le_antisymm (by simpa using h) (squares y))
      subst this
      have := O.zero
      rwa [show (0 : Fin (m + 1) → ℝ) = pt 0 0 by rw [← zero_smul ℝ (pt 0 0), pt_smul]; simp] at this
    · have h1 : pt 1 (t⁻¹ • y) ∈ C := by
        rw [sized, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        calc t⁻¹ * (t⁻¹ * y ⬝ᵥ y) ≤ t⁻¹ * (t⁻¹ * (ρ * t) ^ 2) := by gcongr
          _ = ρ ^ 2 := by field_simp
      have h2 := O.scale t t0.le _ h1
      rwa [pt_smul, smul_smul, mul_inv_cancel₀ t0.ne', one_smul, mul_one] at h2

#print axioms pairs
#print axioms fits
#print axioms fill
#print axioms most
#print axioms spins
#print axioms quarter
#print axioms across
#print axioms round
end Round
