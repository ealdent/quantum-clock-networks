import Spacetime

/- The constraints of general relativity as they are written on a slice of
   space. There is one for each vector field ξ on the slice, which moves
   points within it, and one for each function N, which pushes the slice
   forward by the amount N. -/
namespace Slice
open Polynomial Module Spacetime

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
variable (C : Region k R n) (q : Fin n → Fin n → R)

/-- The commutator of two constraints, found by Dirac. Here q is the inverse
    metric of the slice. With the sign of q changed the same formula belongs
    to a space of four dimensions without time, and with q = 0 to the limit
    in which light does not move. -/
def dirac (a b : (Fin n → R) × R) : (Fin n → R) × R :=
  (bracket C a.1 b.1 + fun i => ∑ j, q i j * (a.2 * C.d j b.2 - b.2 * C.d j a.2),
    along C a.1 b.2 - along C b.1 a.2)

variable {C q} {H : Submodule k ((Fin n → R) × R)}

/-- The members of H that act within the slice. -/
def within (H : Submodule k ((Fin n → R) × R)) : Submodule k (Fin n → R) :=
  H.comap (LinearMap.inl k _ _)
/-- The members of H that only push the slice. -/
def pushes (H : Submodule k ((Fin n → R) × R)) : Submodule k R := H.comap (LinearMap.inr k _ _)

theorem mem_within {ξ : Fin n → R} : ξ ∈ within H ↔ (ξ, (0:R)) ∈ H := Iff.rfl
theorem mem_pushes {N : R} : N ∈ pushes H ↔ ((0 : Fin n → R), N) ∈ H := Iff.rfl

theorem along_zero (X : Fin n → R) : along C X 0 = 0 := by simp [along]
theorem zero_along (f : R) : along C 0 f = 0 := by simp [along]

/-- H contains the commutators of its members with those of its members that
    act within the slice. -/
def Covariant (C : Region k R n) (q : Fin n → Fin n → R) (H : Submodule k ((Fin n → R) × R)) : Prop :=
  ∀ ξ, (ξ, (0:R)) ∈ H → ∀ b ∈ H, dirac C q (ξ, 0) b ∈ H

/-- The metric does not enter these commutators. -/
theorem dirac_within (ξ : Fin n → R) (b : (Fin n → R) × R) :
    dirac C q (ξ, 0) b = (bracket C ξ b.1, along C ξ b.2) := by
  unfold dirac
  refine Prod.ext ?_ ?_
  · funext i
    simp
  · simp [along_zero]

theorem within_closed (cov : Covariant C q H) : Closed C (within H) := fun X hX Y hY => by
  have := cov X hX (Y, 0) hY
  rw [dirac_within, along_zero] at this
  exact this

/-- A quotient by part of a subspace. -/
def part {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (f : V →ₗ[k] W)
    (H : Submodule k W) : (V ⧸ H.comap f) →ₗ[k] (W ⧸ H) := (H.comap f).mapQ H f le_rfl
theorem part_injective {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (H : Submodule k W) : Function.Injective (part f H) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ a
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.Quotient.mk_eq_zero H).mp ha)

/-- If one push is a function of the coordinate and every movement within the
    slice is in H, all pushes are in H. -/
theorem every_push [CharZero k] (cov : Covariant C q H) (all : within H = ⊤) (i : Fin n) :
    ∀ (m : ℕ) (p : k[X]), p.natDegree = m + 1 → aeval (C.x i) p ∈ pushes H → ∀ f, f ∈ pushes H := by
  have step : ∀ N ∈ pushes H, ∀ f, f * C.d i N ∈ pushes H := fun N hN f => by
    have h1 : (Pi.single i f : Fin n → R) ∈ within H := by rw [all]; trivial
    have := cov (Pi.single i f) h1 (0, N) hN
    rw [dirac_within] at this
    have e : along C (Pi.single i f) N = f * C.d i N := by
      simp only [along, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have b : bracket C (Pi.single i f) 0 = 0 := by
      funext j; simp [bracket, along_zero, zero_along]
    rw [e, b] at this
    exact this
  have der : ∀ p : k[X], C.d i (aeval (C.x i) p) = aeval (C.x i) (derivative p) := fun p => by
    rw [Derivation.map_aeval, C.dx, if_pos rfl, smul_eq_mul, mul_one]
  intro m
  induction m with
  | zero =>
    intro p hp mem f
    obtain ⟨c, hc⟩ : ∃ c, derivative p = Polynomial.C c := ⟨_, eq_C_of_natDegree_eq_zero (by
      have := natDegree_derivative_lt (p := p) (by omega)
      omega)⟩
    have c0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      have := natDegree_eq_zero_of_derivative_eq_zero hc
      omega
    have := step _ mem (f * algebraMap k R c⁻¹)
    rw [der, hc, aeval_C, mul_assoc, ← map_mul, inv_mul_cancel₀ c0, map_one, mul_one] at this
    exact this
  | succ m ih =>
    intro p hp mem
    refine ih (derivative p) ?_ ?_
    · refine le_antisymm (by have := natDegree_derivative_lt (p := p) (by omega); omega)
        (le_natDegree_of_ne_zero ?_)
      rw [coeff_derivative, ← hp]
      refine mul_ne_zero (fun z => ?_) (Nat.cast_add_one_ne_zero _)
      rw [coeff_natDegree, leadingCoeff_eq_zero] at z
      rw [z, natDegree_zero] at hp; omega
    · have := step _ mem 1
      rwa [one_mul, der] at this

/-- If every movement within the slice is in H and finitely many constraints
    are missing, none is. -/
theorem all_of_within [CharZero k] (cov : Covariant C q H) (all : within H = ⊤) (pos : 0 < n)
    [FiniteDimensional k (((Fin n → R) × R) ⧸ H)] : H = ⊤ := by
  let i : Fin n := ⟨0, pos⟩
  have : FiniteDimensional k (R ⧸ pushes H) :=
    Module.Finite.of_injective _ (part_injective (LinearMap.inr k (Fin n → R) R) H)
  let ψ : k[X] →ₗ[k] R ⧸ pushes H :=
    (pushes H).mkQ ∘ₗ (aeval (C.x i)).toLinearMap ∘ₗ LinearMap.mulLeft k X
  have : ¬ Function.Injective ψ := fun inj =>
    Polynomial.not_finite (Module.Finite.of_injective ψ inj)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at this
  push_neg at this
  obtain ⟨u, hu, u0⟩ := this
  have mem : aeval (C.x i) (X * u) ∈ pushes H := by
    rw [LinearMap.mem_ker] at hu
    exact (Submodule.Quotient.mk_eq_zero _).mp hu
  have P := every_push cov all i u.natDegree (X * u) (natDegree_X_mul u0) mem
  rw [Submodule.eq_top_iff']
  rintro ⟨ξ, N⟩
  have h1 : (ξ, (0:R)) ∈ H := by rw [← mem_within, all]; trivial
  have := H.add_mem h1 (mem_pushes.mp (P N))
  simpa using this

/-- **At least one for each dimension of space, without the disputed
    commutator.** Only movements within the slice are used, so the result
    does not depend on q or on how the commutator of two pushes is defined
    in a quantum theory. -/
theorem space [CharZero k] (cov : Covariant C q H) (h : H ≠ ⊤) :
    (n : Cardinal) ≤ Module.rank k (((Fin n → R) × R) ⧸ H) := by
  by_cases all : within H = ⊤
  · by_cases fin : FiniteDimensional k (((Fin n → R) × R) ⧸ H)
    · rcases Nat.eq_zero_or_pos n with rfl | pos
      · simp
      · exact absurd (all_of_within cov all pos) h
    · have := (not_iff_not.mpr (Module.rank_lt_aleph0_iff (R := k) (M := ((Fin n → R) × R) ⧸ H))).mpr fin
      exact (Cardinal.nat_lt_aleph0 n).le.trans (not_lt.mp this)
  · have h1 := least (within_closed cov) all
    have h2 : Module.rank k ((Fin n → R) ⧸ within H) ≤ Module.rank k (((Fin n → R) × R) ⧸ H) :=
      LinearMap.rank_le_of_injective (part (LinearMap.inl k (Fin n → R) R) H) (part_injective _ H)
    exact h1.trans h2

/-- **One more, with it.** If H also contains the commutators of its pushes,
    and the metric is not zero at any point, the least number is the
    dimension of spacetime. -/
theorem spacetime [CharZero k] (cl : ∀ a ∈ H, ∀ b ∈ H, dirac C q a b ∈ H) (pos : 0 < n)
    (metric : ∀ p : R →ₐ[k] k, ∃ i j, p (q i j) ≠ 0) (h : H ≠ ⊤) :
    ((n + 1 : ℕ) : Cardinal) ≤ Module.rank k (((Fin n → R) × R) ⧸ H) := by
  have cov : Covariant C q H := fun ξ hξ b hb => cl _ hξ b hb
  by_contra low
  have low := not_le.mp low
  have fin : FiniteDimensional k (((Fin n → R) × R) ⧸ H) :=
    Module.rank_lt_aleph0_iff.mp (low.trans (Cardinal.nat_lt_aleph0 _))
  have ge := space cov h
  rw [← finrank_eq_rank] at low ge
  have low : finrank k (((Fin n → R) × R) ⧸ H) < n + 1 := by exact_mod_cast low
  have ge : n ≤ finrank k (((Fin n → R) × R) ⧸ H) := by exact_mod_cast ge
  have inj := part_injective (LinearMap.inl k (Fin n → R) R) H
  have finL : FiniteDimensional k ((Fin n → R) ⧸ within H) := Module.Finite.of_injective _ inj
  have : FiniteDimensional k ((Fin n → R) ⧸ H.comap (LinearMap.inl k (Fin n → R) R)) := finL
  have leL : finrank k ((Fin n → R) ⧸ within H) ≤ finrank k (((Fin n → R) × R) ⧸ H) :=
    LinearMap.finrank_le_finrank_of_injective inj
  by_cases all : within H = ⊤
  · exact h (all_of_within cov all pos)
  · have geL := least (within_closed cov) all
    rw [← finrank_eq_rank] at geL
    have geL : n ≤ finrank k ((Fin n → R) ⧸ within H) := by exact_mod_cast geL
    obtain ⟨p, hp⟩ := point (within_closed cov) pos (by omega)
    have onto : Function.Surjective (part (LinearMap.inl k (Fin n → R) R) H) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        change finrank k ((Fin n → R) ⧸ within H) = _; omega)).mp inj
    -- every push can be completed by a movement within the slice
    have lift : ∀ N : R, ∃ ξ : Fin n → R, (ξ, N) ∈ H := fun N => by
      obtain ⟨w, hw⟩ := onto (H.mkQ (0, N))
      obtain ⟨ξ, rfl⟩ := Submodule.mkQ_surjective _ w
      refine ⟨-ξ, ?_⟩
      have : H.mkQ (ξ, 0) = H.mkQ (0, N) := hw
      have := (Submodule.Quotient.eq H).mp this.symm
      simpa using this
    have kill : ∀ η ∈ within H, ∀ f, p (along C η f) = 0 := fun η hη f => by
      rw [along, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_mul, (hp η).mp hη j, zero_mul]
    obtain ⟨y, hy⟩ : ∃ y : Fin n → R, ∀ j, y j = C.x j - algebraMap k R (p (C.x j)) := ⟨_, fun _ => rfl⟩
    have py : ∀ j, p (y j) = 0 := fun j => by rw [hy, map_sub, AlgHom.commutes]; simp
    have dy : ∀ (X : Fin n → R) j, along C X (y j) = X j := fun X j => by
      rw [hy, sub_eq_add_neg, along_add, along_x]
      have : along C X (-algebraMap k R (p (C.x j))) = 0 := by simp [along]
      rw [this, add_zero]
    have mem : ∀ i j, (Pi.single i (y j) : Fin n → R) ∈ within H := fun i j => (hp _).mpr fun l => by
      by_cases e : l = i
      · subst e; rw [Pi.single_eq_same]; exact py j
      · rw [Pi.single_eq_of_ne e, map_zero]
    -- the push by 1 is in H
    have one : ((0 : Fin n → R), (1 : R)) ∈ H := by
      obtain ⟨ξ, hξ⟩ := lift 1
      have : ξ ∈ within H := (hp ξ).mpr fun j => by
        have h1 := cov (Pi.single j (y j)) (mem j j) (ξ, 1) hξ
        rw [dirac_within] at h1
        have z : along C (Pi.single j (y j)) 1 = 0 := by simp [along]
        rw [z] at h1
        have h2 := (hp _).mp h1 j
        change p (along C (Pi.single j (y j)) (ξ j) - along C ξ ((Pi.single j (y j) : Fin n → R) j)) = 0 at h2
        rw [map_sub, kill _ (mem j j), Pi.single_eq_same, dy, zero_sub, neg_eq_zero] at h2
        exact h2
      have := H.sub_mem hξ this
      simpa using this
    -- so is the push by a coordinate that is zero at the point
    have two : ∀ j, ((0 : Fin n → R), y j) ∈ H := fun j => by
      obtain ⟨ξ, hξ⟩ := lift (y j)
      have h1 := cov (Pi.single j (y j)) (mem j j) (ξ, y j) hξ
      rw [dirac_within] at h1
      simp only [dy, Pi.single_eq_same] at h1
      have h2 := H.sub_mem h1 hξ
      rw [Prod.mk_sub_mk, sub_self] at h2
      have h3 : ∀ i, p (ξ i) = - p (along C ξ ((Pi.single j (y j) : Fin n → R) i)) := fun i => by
        have := (hp _).mp h2 i
        change p (along C (Pi.single j (y j)) (ξ i) - along C ξ ((Pi.single j (y j) : Fin n → R) i) - ξ i) = 0
          at this
        rw [map_sub, map_sub, kill _ (mem j j)] at this
        linear_combination - this
      have hj : p (ξ j) = 0 := by
        have := h3 j
        rw [Pi.single_eq_same, dy] at this
        have : (2 : k) * p (ξ j) = 0 := by linear_combination this
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      have : ξ ∈ within H := (hp ξ).mpr fun i => by
        by_cases e : i = j
        · rw [e, hj]
        · rw [h3 i, Pi.single_eq_of_ne e, along_zero, map_zero, neg_zero]
      have := H.sub_mem hξ this
      simpa using this
    -- and their commutator is a movement of the point itself
    obtain ⟨i, j, hq⟩ := metric p
    have h1 := cl _ one _ (two j)
    have h2 : (fun i => q i j) ∈ within H := by
      rw [mem_within]
      convert h1 using 1
      unfold dirac
      refine Prod.ext (funext fun i => ?_) ?_
      · have dd : ∀ l, C.d l (y j) = if l = j then 1 else 0 := fun l => by
          rw [hy, map_sub, C.dx, Derivation.map_algebraMap, sub_zero]
        simp [bracket, zero_along, dd]
      · simp [zero_along]
    exact hq ((hp _).mp h2 i)

/-- The constraints that keep a point of the slice, and the slice at that
    point, are closed, and n + 1 in number are missing. -/
theorem stay (C : Region k R n) (q : Fin n → Fin n → R) (p : R →ₐ[k] k) :
    ∃ H : Submodule k ((Fin n → R) × R), (∀ a, a ∈ H ↔ (∀ i, p (a.1 i) = 0) ∧ p a.2 = 0) ∧
      (∀ a ∈ H, ∀ b ∈ H, dirac C q a b ∈ H) ∧ finrank k (((Fin n → R) × R) ⧸ H) = n + 1 := by
  let g : ((Fin n → R) × R) →ₗ[k] (Fin n → k) × k :=
    LinearMap.prodMap (LinearMap.pi fun i => p.toLinearMap ∘ₗ LinearMap.proj i) p.toLinearMap
  have mem : ∀ a, a ∈ LinearMap.ker g ↔ (∀ i, p (a.1 i) = 0) ∧ p a.2 = 0 := fun a => by
    rw [LinearMap.mem_ker, Prod.ext_iff, funext_iff]; rfl
  have kill : ∀ η : Fin n → R, (∀ i, p (η i) = 0) → ∀ f, p (along C η f) = 0 := fun η hη f => by
    rw [along, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, hη j, zero_mul]
  refine ⟨LinearMap.ker g, mem, fun a ha b hb => ?_, ?_⟩
  · rw [mem] at *
    refine ⟨fun i => ?_, ?_⟩
    · simp only [dirac, Pi.add_apply, bracket, map_add, map_sub, kill _ ha.1, kill _ hb.1, map_sum, map_mul,
        ha.2, hb.2, zero_mul, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    · simp only [dirac, map_sub, kill _ ha.1, kill _ hb.1, sub_self]
  · have sg : Function.Surjective g := fun v =>
      ⟨(fun i => algebraMap k R (v.1 i), algebraMap k R v.2), Prod.ext (funext fun i => by
        show p (algebraMap k R (v.1 i)) = v.1 i
        rw [AlgHom.commutes]; rfl) (by
        show p (algebraMap k R v.2) = v.2
        rw [AlgHom.commutes]; rfl)⟩
    rw [(g.quotKerEquivOfSurjective sg).finrank_eq, Module.finrank_prod, finrank_fin_fun, Module.finrank_self]

#print axioms dirac_within
#print axioms within_closed
#print axioms every_push
#print axioms all_of_within
#print axioms space
#print axioms spacetime
#print axioms stay
end Slice
