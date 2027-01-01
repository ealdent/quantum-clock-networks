import Sole
import Place

/- Spacetime from the pattern of interactions. The input is a set of
   constraints with its commutators, the subset of idle ones, and a notion
   of later that the idle ones respect. -/
namespace Arise
open Set Later Round Light

variable {G : Type*} [AddCommGroup G] [Module ℝ G] {m : ℕ}

/-- The pattern of interactions. G is the space of constraints, b the
    commutator, and `see x` lists the independent interactions in x, so that
    x is idle if `see x = 0`. An idle constraint changes the differences of
    the readings, because its commutator with x is another constraint. C is
    the set of differences that count as later. Nothing is said about space,
    distance, light or speed. -/
structure Ordered (b : G →ₗ[ℝ] G →ₗ[ℝ] G) (see : G →ₗ[ℝ] (Fin (m + 1) → ℝ)) (C : Set (Fin (m + 1) → ℝ)) :
    Prop where
  laws : Table.Laws b
  onto : Function.Surjective see
  /-- commutators of idle constraints are idle -/
  closed : ∀ h k, see h = 0 → see k = 0 → see (b h k) = 0
  /-- an idle constraint that affects no interaction is zero -/
  hidden : ∀ h, see h = 0 → (∀ x, see (b h x) = 0) → h = 0
  order : Order C
  /-- idle constraints respect the order -/
  kept : ∀ h, see h = 0 → ∀ A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ),
    (∀ x, A (see x) = see (b h x)) → Keeps A C
  /-- no idle constraint only stretches all differences alike -/
  pure : ∀ h, see h = 0 → ¬ ∀ x, see (b h x) = see x

variable {b : G →ₗ[ℝ] G →ₗ[ℝ] G} {see : G →ₗ[ℝ] (Fin (m + 1) → ℝ)} {C C' : Set (Fin (m + 1) → ℝ)}

/-- The motions of the differences. -/
theorem Ordered.acts (W : Ordered b see C) :
    ∃ act : LinearMap.ker see →ₗ[ℝ] ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)),
      (∀ h x, act h (see x) = see (b h x)) ∧ Function.Injective act ∧ (∀ A ∈ LinearMap.range act, Keeps A C) ∧
      LinearMap.id ∉ LinearMap.range act ∧
      ∀ A ∈ LinearMap.range act, ∀ B ∈ LinearMap.range act, A ∘ₗ B - B ∘ₗ A ∈ LinearMap.range act := by
  obtain ⟨σ, hσ⟩ := see.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr W.onto)
  have hσ : ∀ v, see (σ v) = v := fun v => LinearMap.congr_fun hσ v
  let act : LinearMap.ker see →ₗ[ℝ] ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) :=
    { toFun := fun h => see ∘ₗ b h ∘ₗ σ
      map_add' := fun x y => LinearMap.ext fun v => by simp
      map_smul' := fun c x => LinearMap.ext fun v => by simp }
  have e : ∀ h x, act h (see x) = see (b h x) := fun h x => by
    have := W.closed h (σ (see x) - x) h.2 (by rw [map_sub, hσ, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at this
    exact this
  refine ⟨act, e, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    exact Subtype.ext (W.hidden h h.2 fun x => by rw [← e, hh]; rfl)
  · rintro _ ⟨h, rfl⟩
    exact W.kept h h.2 _ (e h)
  · rintro ⟨h, hh⟩
    exact W.pure h h.2 fun x => by rw [← e, hh]; rfl
  · rintro _ ⟨h, rfl⟩ _ ⟨k, rfl⟩
    refine ⟨⟨b h k, W.closed h k h.2 k.2⟩, LinearMap.ext fun v => ?_⟩
    obtain ⟨x, rfl⟩ := W.onto v
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, e, e, e, e, e, W.laws.jacobi, map_add,
      add_sub_cancel_right]

/-- The same pattern in other coordinates for the differences. -/
theorem Ordered.recoord (W : Ordered b see C) (Q : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ)) :
    Ordered b (Q.symm.toLinearMap ∘ₗ see) (Q ⁻¹' C) := by
  have z : ∀ x, (Q.symm.toLinearMap ∘ₗ see) x = 0 ↔ see x = 0 := fun x => Q.symm.map_eq_zero_iff
  refine ⟨W.laws, Q.symm.surjective.comp W.onto, fun h k hh hk => ?_, fun h hh al => ?_, W.order.recoord Q,
    fun h hh A hA => ?_, fun h hh al => ?_⟩
  · exact (z _).mpr (W.closed h k ((z h).mp hh) ((z k).mp hk))
  · exact W.hidden h ((z h).mp hh) fun x => (z _).mp (al x)
  · have K := W.kept h ((z h).mp hh) (Q.toLinearMap ∘ₗ A ∘ₗ Q.symm.toLinearMap) fun x => by
      have := hA x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this ⊢
      rw [this, Q.apply_symm_apply]
    have := K.recoord Q
    convert this using 1
    exact LinearMap.ext fun v => by simp
  · exact W.pure h ((z h).mp hh) fun x => Q.symm.injective (al x)

theorem same_idle (Q : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ)) :
    LinearMap.ker (Q.symm.toLinearMap ∘ₗ see) = LinearMap.ker see :=
  LinearEquiv.ker_comp Q.symm see

/-- **There cannot be many idle constraints.** With n independent
    interactions there are at most n(n-1)/2 independent idle ones. -/
theorem Ordered.most (W : Ordered b see C) : 2 * Module.finrank ℝ (LinearMap.ker see) ≤ (m + 1) * m := by
  obtain ⟨Q, -, frame⟩ := W.order.frame
  have W' := W.recoord Q
  obtain ⟨act, e, inj, keep, pure, -⟩ := W'.acts
  have h := Round.most W'.order frame (LinearMap.range act) keep pure
  rw [LinearMap.finrank_range_of_inj inj, same_idle] at h
  have := pairs (m + 1)
  rw [Nat.add_sub_cancel] at this
  omega

/-- Stretching space by ρ. -/
noncomputable def stretch (ρ : ℝ) (ρ0 : ρ ≠ 0) : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun v := pt (v 0) (ρ • Fin.tail v)
  invFun v := pt (v 0) (ρ⁻¹ • Fin.tail v)
  map_add' v w := by rw [pt_add, ← smul_add]; rfl
  map_smul' c v := by
    rw [RingHom.id_apply, pt_smul, smul_comm c ρ]; rfl
  left_inv v := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [Fin.tail, ρ0]
  right_inv v := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [Fin.tail, ρ0]

/-- **Coordinates of space and time.** With as many idle constraints as
    possible there are coordinates in which "later" is the light cone and
    the idle constraints are the rotations and boosts. -/
theorem Ordered.coordinates (three : 3 ≤ m) (W : Ordered b see C)
    (many : (m + 1) * m ≤ 2 * Module.finrank ℝ (LinearMap.ker see)) :
    ∃ (Q : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ)) (l : Fin (m + 1) → Fin (m + 1) → G),
      Q ⁻¹' C = cone m ∧ Table.Pattern b (Q.symm.toLinearMap ∘ₗ see) (Light.sign m) l := by
  have two := pairs (m + 1)
  rw [Nat.add_sub_cancel] at two
  have count : Fintype.card (Pairs (m + 1)) ≤ Module.finrank ℝ (LinearMap.ker see) := by omega
  obtain ⟨Q₁, mid, frame⟩ := W.order.frame
  have W₁ := W.recoord Q₁
  obtain ⟨act₁, e₁, inj₁, keep₁, pure₁, -⟩ := W₁.acts
  obtain ⟨ρ, ρ0, h⟩ := round three W₁.order mid (spins W₁.order frame (LinearMap.range act₁) keep₁ pure₁
    (by rwa [LinearMap.finrank_range_of_inj inj₁, same_idle]))
  let D := stretch (m := m) ρ ρ0.ne'
  let Q := D.trans Q₁
  have hC : Q ⁻¹' C = cone m := by
    ext v
    show pt (v 0) (ρ • Fin.tail v) ∈ Q₁ ⁻¹' C ↔ _
    rw [h, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_pow, ← mul_assoc, ← sq,
      mul_le_mul_iff_right₀ (by positivity)]
    refine and_congr Iff.rfl ?_
    rw [show Fin.tail v ⬝ᵥ Fin.tail v = ∑ j : Fin m, v j.succ ^ 2 from Finset.sum_congr rfl fun j _ => (sq _).symm]
  have W₂ := W.recoord Q
  rw [hC] at W₂
  obtain ⟨act, e, inj, keep, pure, closed⟩ := W₂.acts
  obtain ⟨all, made⟩ := lorentz (by omega) (LinearMap.range act) keep pure closed
    (by rwa [LinearMap.finrank_range_of_inj inj, same_idle])
  choose l hl using all
  refine ⟨Q, fun i j => l i j, hC, W₂.laws, W₂.onto, sign_unit, fun i j => (l i j).2, fun i j x => ?_,
    fun h hh => ?_, W₂.hidden⟩
  · rw [← e, hl]; rfl
  · have h1 := made (act ⟨h, hh⟩) ⟨_, rfl⟩
    have h2 : (⟨h, hh⟩ : LinearMap.ker (Q.symm.toLinearMap ∘ₗ see)) =
        ∑ i, ∑ j, (Light.sign m j * act ⟨h, hh⟩ (Pi.single j 1) i / 2) • l i j := by
      refine inj ?_
      conv_lhs => rw [h1]
      simp only [map_sum, map_smul, hl]
    have h3 := congrArg Subtype.val h2
    simp only [AddSubmonoidClass.coe_finset_sum, Submodule.coe_smul] at h3
    rw [h3]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- **Spacetime from the pattern of interactions.** Suppose that there are
    n = m + 1 independent interactions, at least four, that idle constraints
    respect some notion of later, and that there are as many of them as this
    allows. Then the constraints are the motions of a spacetime:

    1. Later means that the distance is at most the time, in suitable
       coordinates with one time and m directions of space. So there is a
       largest speed. It is finite and the same in all directions.
    2. Constraints move the points of a space with n dimensions, and have the
       commutators of these motions.
    3. Different constraints are different motions.
    4. The points with value one form the space. All motions keep it.
    5. All motions keep the interval, time squared less distance squared, of
       a difference.
    6. Every direction at every point is that of some constraint.
    7. A constraint changes a reading as it moves one of the points. So the
       idle constraints are those that leave this point where it is.
    8. They tell this point from all others but its opposite.

    One number Λ is left open. The space is flat if it is zero, and it is
    curved to one or the other side if it is not. -/
theorem Ordered.spacetime (three : 3 ≤ m) (W : Ordered b see C)
    (many : (m + 1) * m ≤ 2 * Module.finrank ℝ (LinearMap.ker see)) :
    ∃ (Q : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ)) (Λ : ℝ)
      (motion : G →ₗ[ℝ] Module.End ℝ ((Fin (m + 1) → ℝ) × ℝ)),
      (∀ v, Q v ∈ C ↔ 0 ≤ v 0 ∧ ∑ i : Fin m, v i.succ ^ 2 ≤ v 0 ^ 2) ∧
      (∀ x y, motion (b x y) = motion x * motion y - motion y * motion x) ∧
      Function.Injective motion ∧
      (∀ x w, Place.dist (Light.sign m) Λ w (motion x w) = 0) ∧
      (∀ x v, form v (motion x (v, 0)).1 = 0) ∧
      (∀ w u, Place.dist (Light.sign m) Λ w w = 1 → Place.dist (Light.sign m) Λ w u = 0 → ∃ x, motion x w = u) ∧
      (∀ x, motion x (0, 1) = (Q.symm (see x), 0)) ∧
      ∀ w, Place.dist (Light.sign m) Λ w w = 1 →
        ((∀ h, see h = 0 → motion h w = 0) ↔ w = (0, 1) ∨ w = (0, -1)) := by
  obtain ⟨Q, l, hC, P⟩ := W.coordinates three many
  obtain ⟨Λ, motion, h1, h2, h3, h4, h5, h6, h7⟩ := Place.space P (by rw [Fintype.card_fin]; omega)
  refine ⟨Q, Λ, motion, fun v => ?_, h1, h2, h3, h4, h5, h6, fun w hw => ?_⟩
  · show v ∈ Q ⁻¹' C ↔ _
    rw [hC]; rfl
  · rw [← h7 w hw]
    exact forall_congr' fun h => imp_congr Q.symm.map_eq_zero_iff.symm Iff.rfl

/-- **The interactions leave no choice of the light cone.** Two orders that
    the idle constraints respect are equal, or one is the other with past and
    future exchanged. -/
theorem Ordered.sole (three : 3 ≤ m) (W : Ordered b see C) (W' : Ordered b see C')
    (many : (m + 1) * m ≤ 2 * Module.finrank ℝ (LinearMap.ker see)) : C' = C ∨ C' = -C := by
  obtain ⟨Q, l, hC, P⟩ := W.coordinates three many
  have W₂ := W'.recoord Q
  have h := Sole.lone three W₂.order fun A hA => by
    let c : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j => Light.sign m j * A (Pi.single j 1) i / 2
    refine W₂.kept (∑ i, ∑ j, c i j • l i j) ?_ A fun x => ?_
    · simp only [map_sum, map_smul, P.idle, smul_zero, Finset.sum_const_zero]
    · conv_lhs => rw [made A fun i j => hA _ _]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, P.turns]
      rfl
  have back : ∀ S T : Set (Fin (m + 1) → ℝ), Q ⁻¹' S = Q ⁻¹' T → S = T := fun S T => Q.surjective.preimage_injective.eq_iff.mp
  rcases h with h | h
  · exact Or.inl (back _ _ (h.trans hC.symm))
  · refine Or.inr (back _ _ (h.trans ?_))
    rw [← hC]
    ext v
    show Q (-v) ∈ C ↔ -Q v ∈ C
    rw [map_neg]

#print axioms Ordered.acts
#print axioms Ordered.recoord
#print axioms Ordered.most
#print axioms Ordered.coordinates
#print axioms Ordered.spacetime
#print axioms Ordered.sole
end Arise
