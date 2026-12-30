import Match

/- Reflections of states with all four entries, and of states of the positive space. Pairs made in the same way are reflected to such pairs. So the length of a state is not negative if it belongs to such a pair. -/
namespace Conjugate
open Swaps Mirror Weave Entries Relations Poles Column Fused Pile Stage Choices Match
open scoped ComplexConjugate

/-- The reflection of a point with its row. -/
def facing (p : Place) : Place := (p.1.bar, p.2)

theorem facing_facing (p : Place) : facing (facing p) = p := Prod.ext (Subtype.ext (Complex.conj_conj _)) rfl

theorem bar_empty {P : Type*} (c : P → P) : bar c (bare : States P) = bare := bar_word c []

theorem bar_wipe (a b : Bool) (y : ℂ) (s : Acts) : bar facing (wipe a b y s) = wipe a b (conj y) (bar facing s) := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, bar_add, hx, hy]
  | mul a x hx => simp only [map_smul, bar_smul, hx]
  | one w =>
    induction w generalizing a b with
    | nil =>
      change bar facing (wipe a b y bare) = wipe a b (conj y) (bar facing bare)
      rw [bar_empty, wipe_bare, wipe_bare]
      split_ifs
      · exact bar_empty _
      · exact bar_zero _
    | cons l r ih =>
      obtain ⟨⟨z, c⟩, d⟩ := l
      have e : (Right.bar z).1 = conj z.1 := rfl
      rw [← put_word, wipe_put, bar_put, facing, wipe_put, bar_smul]
      simp only [bar_add, bar_smul, bar_put, ih, e, Fintype.sum_bool, facing, map_inv₀, map_sub, map_pow, map_add, map_mul, map_one]
      split_ifs
      · simp only [bar_add, bar_smul, bar_put, ih, facing, map_sub, map_add, map_one]
      · rw [bar_zero]

theorem close_bar (s : Acts) : close (bar facing s) = conj (close s) := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, bar_add, hx, hy]
  | mul a x hx => simp only [map_smul, bar_smul, hx, smul_eq_mul, map_mul]
  | one w =>
    induction w with
    | nil =>
      change close (bar facing bare) = conj (close bare)
      rw [bar_empty, close_bare, map_one]
    | cons l r ih =>
      obtain ⟨⟨z, c⟩, d⟩ := l
      rw [← put_word, bar_put, facing, close_put, close_put]
      split_ifs
      · exact ih
      · exact (map_zero _).symm

/-- Reflecting both states conjugates the overlap. -/
theorem meet_bar (s t : Acts) : meet (bar facing s) (bar facing t) = conj (meet s t) := by
  induction s using every with
  | zero => simp
  | add x y hx hy => simp only [map_add, bar_add, LinearMap.add_apply, hx, hy]
  | mul a x hx => simp only [map_smul, bar_smul, LinearMap.smul_apply, hx, smul_eq_mul, map_mul]
  | one w =>
    induction w generalizing t with
    | nil =>
      change meet (bar facing bare) (bar facing t) = conj (meet bare t)
      rw [bar_empty, meet_bare, meet_bare, close_bar]
    | cons l u ih =>
      obtain ⟨⟨y, a⟩, b⟩ := l
      rw [← put_word, bar_put, facing, meet_put, meet_put, show (Right.bar y).1 = conj y.1 from rfl, ← bar_wipe, ih]

/-- The reflection as a map. -/
noncomputable def turned {P : Type*} (c : P → P) : States P →ₛₗ[starRingEnd ℂ] States P := { toFun := bar c, map_add' := bar_add c, map_smul' := bar_smul c }

theorem bar_void {x : Acts} (h : Void x) : Void (bar facing x) := fun t => by rw [← bar_bar facing_facing t, meet_bar, h, map_zero]

theorem hc (z : Wide) : (Wide.bar z).1 = conj z.1 := rfl

theorem cc (z : Wide) : Wide.bar (Wide.bar z) = z := Subtype.ext (Complex.conj_conj _)

theorem bar_null {x : States Wide} (h : x ∈ nulls) : bar Wide.bar x ∈ nulls := fun t => by rw [← bar_bar cc t, pair_bar hc, h, map_zero]

/-- The reflection of a state. -/
noncomputable def back : State →ₛₗ[starRingEnd ℂ] State := voids.mapQ voids (turned facing) fun _ h => bar_void h

/-- The reflection of a combination of words that can be seen. -/
noncomputable def calm : Wave →ₛₗ[starRingEnd ℂ] Wave := nulls.mapQ nulls (turned Wide.bar) fun _ h => bar_null h

theorem back_state (s : Acts) : back (state s) = state (bar facing s) := rfl

theorem calm_wave (s : States Wide) : calm (wave s) = wave (bar Wide.bar s) := rfl

theorem back_vac : back vac = vac := congrArg state (bar_empty _)

theorem calm_still : calm still = still := congrArg wave (bar_empty _)

theorem back_entry (a b : Bool) (z : Right) (q : State) : back (entry a b z q) = entry a b z.bar (back q) := by
  obtain ⟨s, rfl⟩ := state_surjective q
  exact congrArg state (bar_put _ _ _ s)

theorem calm_add (b : Bool) (z : Wide) (q : Wave) : calm (add b z q) = add b z.bar (calm q) := by
  obtain ⟨s, rfl⟩ := wave_surjective q
  exact congrArg wave (bar_put _ _ _ s)

/-- The reflection of a combination of labels. -/
noncomputable def turning : Marks →ₛₗ[starRingEnd ℂ] Marks where
  toFun x := x.sum fun l a => conj a • mark (reflect l)
  map_add' x y := Finsupp.sum_add_index' (by simp) fun l a b => by rw [map_add, add_smul]
  map_smul' a x := by
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun w _ => by rw [smul_eq_mul, map_mul, mul_smul]

theorem turning_mark (l : Label) : turning (mark l) = mark (reflect l) := by simp [turning, mark]

theorem marks_every {p : Marks → Prop} (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (mul : ∀ (a : ℂ) x, p x → p (a • x)) (one : ∀ l, p (mark l)) (x : Marks) : p x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single l a =>
    have : Finsupp.single l a = a • mark l := by simp [mark]
    exact this ▸ mul a _ (one l)

theorem reflect_reflect (l : Label) : reflect (reflect l) = l := by
  obtain ⟨u, w⟩ := l
  refine Prod.ext ?_ ?_
  · simp only [reflect, turnover, List.map_map]
    conv_rhs => rw [← List.map_id u]
    refine List.map_congr_left fun p _ => ?_
    exact Prod.ext (Subtype.ext (Complex.conj_conj p.1.1)) rfl
  · simp only [reflect, mirror, List.map_map]
    conv_rhs => rw [← List.map_id w]
    refine List.map_congr_left fun p _ => ?_
    exact Prod.ext (cc p.1) rfl

theorem turning_turning (x : Marks) : turning (turning x) = x := by
  induction x using marks_every with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul a x hx => rw [map_smulₛₗ, map_smulₛₗ, hx, Complex.conj_conj]
  | one l => rw [turning_mark, turning_mark, reflect_reflect]

theorem big_turning (x y : Marks) : big (turning x) (turning y) = conj (big x y) := by
  induction x using marks_every with
  | zero => simp
  | add x x' h h' => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h, h', map_add]
  | mul a x h => rw [map_smulₛₗ, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h, smul_eq_mul, smul_eq_mul, map_mul]
  | one l =>
    induction y using marks_every with
    | zero => simp
    | add y y' h h' => rw [map_add, map_add, map_add, h, h', map_add]
    | mul a y h => rw [map_smulₛₗ, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul, map_mul]
    | one m =>
      have := overlap_kind.herm (reflect l) m
      rw [turning_mark, turning_mark, big_mark, big_mark, ← overlap_kind.herm, reflect_reflect, overlap_comm]

theorem turning_blank {x : Marks} (h : x ∈ blanks) : turning x ∈ blanks := fun t => by rw [← turning_turning t, big_turning, h, map_zero]

/-- The reflection of a state of the positive space. -/
noncomputable def rest : Stand →ₛₗ[starRingEnd ℂ] Stand := blanks.mapQ blanks turning fun _ h => turning_blank h

theorem rest_lift (e : List (Right × Bool)) (q : Wave) : rest (lift e q) = lift (turnover e) (calm q) := by
  obtain ⟨s, rfl⟩ := wave_surjective q
  refine congrArg stand ?_
  induction s using every with
  | zero => simp [turned]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul a x hx => rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hx]
  | one w =>
    have : turned Wide.bar (word w) = word (mirror Wide.bar w) := bar_word _ w
    rw [this, embed_word, embed_word, turning_mark]
    rfl

theorem rest_row (b : Bool) (z : Right) (x : Stand) : rest (row b z x) = row b z.bar (rest x) := by
  induction x using stand_every with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | one e q =>
    rw [row_lift, rest_lift, rest_lift, row_lift, calm_add]
    rfl

/-- **No state of the positive space has a negative length.** -/
theorem rest_pos (x : Stand) : 0 ≤ (scale (rest x) x).re := by
  obtain ⟨m, rfl⟩ := stand_surjective x
  have p := overlap_kind.pos (fun i : m.support => i.1) fun i => m i.1
  have e : m = ∑ i : m.support, m i.1 • mark i.1 := by
    rw [Finset.sum_coe_sort m.support fun i => m i • mark i]
    simpa [mark, Finsupp.sum] using (Finsupp.sum_single m).symm
  have : scale (rest (stand m)) (stand m) = Outgrow.form (fun i j : m.support => overlap (reflect i.1) j.1) (fun i => m i.1) fun i => m i.1 := by
    change big (turning m) m = _
    conv_lhs => rw [e]
    simp only [map_sum, map_smulₛₗ, turning_mark, LinearMap.sum_apply, LinearMap.smul_apply, big_mark, Outgrow.form, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [RingHom.id_apply]; ring
  rw [this]
  exact p

theorem bar_inj : Function.Injective Right.bar := fun y z h => Subtype.ext (by
  have := congrArg (fun p : Right => conj p.1) h
  simpa [Right.bar] using this)

theorem conj_ratio [DecidableEq Right] (B : Finset Right) (t : ℂ) : conj (ratio B t) = ratio (B.image Right.bar) (conj t) := by
  rw [ratio, ratio, map_prod, Finset.prod_image fun _ _ _ _ h => bar_inj h]
  exact Finset.prod_congr rfl fun k _ => by simp [Right.bar, map_ofNat]

variable [DecidableEq Right]

theorem conj_part (S T : Finset Right) : conj (part S T) = part (S.image Right.bar) (T.image Right.bar) := by
  rw [part, part, map_prod, Finset.prod_image fun _ _ _ _ h => bar_inj h]
  exact Finset.prod_congr rfl fun k _ => conj_ratio T k.1

theorem not_image {B : Finset Right} {z : Right} (h : z ∉ B) : z.bar ∉ B.image Right.bar := fun m => by
  obtain ⟨k, hk, e⟩ := Finset.mem_image.mp m
  exact h (bar_inj e ▸ hk)

theorem back_column (B : Finset Right) : back (column B) = column (B.image Right.bar) := by
  induction B using Finset.induction_on with
  | empty => simp [back_vac]
  | insert z B h ih => rw [column_insert h, back_entry, ih, Finset.image_insert, column_insert (not_image h)]

theorem calm_pile (S : Finset Right) : calm (pile S) = pile (S.image Right.bar) := by
  induction S using Finset.induction_on with
  | empty => simp [calm_still]
  | insert z S h ih =>
    have e : (under z).bar = under z.bar := Subtype.ext (by simp [under, Wide.bar, Right.bar])
    rw [pile_insert h, twin, calm_add, calm_add, ih, Finset.image_insert, pile_insert (not_image h), twin, e]
    rfl

theorem turnover_signs (S T : Finset Right) : (turnover (signs S T)).Perm (signs (S.image Right.bar) (T.image Right.bar)) := by
  have l : ∀ S : Finset Right, (S.image Right.bar).toList.Perm (S.toList.map Right.bar) := fun S => by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (S.nodup_toList.map bar_inj)).mpr fun k => ?_
    simp
  have u : ∀ z : Right, (up z).bar = up z.bar := fun z => Subtype.ext (by simp [up, Right.bar])
  refine List.Perm.symm ?_
  rw [turnover, signs, signs, List.map_append, List.map_map, List.map_map]
  refine (((l S).map _).append ((l T).map _)).trans ?_
  rw [List.map_map, List.map_map]
  simp only [Function.comp_def, u]
  exact List.Perm.refl _

theorem powerset_bar (B : Finset Right) : (B.image Right.bar).powerset = B.powerset.image fun S => S.image Right.bar := by
  ext S
  simp only [Finset.mem_powerset, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨T, hT, e⟩ := Finset.subset_image_iff.mp h
    exact ⟨T, by exact_mod_cast hT, e⟩
  · rintro ⟨T, hT, rfl⟩
    exact Finset.image_subset_image hT

theorem rest_tower (B : Finset Right) : rest (tower B) = tower (B.image Right.bar) := by
  rw [tower, map_sum, tower, powerset_bar, Finset.sum_image fun _ _ _ _ h => Finset.image_injective bar_inj h]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smulₛₗ, conj_part, rest_lift, calm_pile, lift_perm (turnover_signs _ _), Finset.image_sdiff _ _ bar_inj]

theorem tidy_image {B : Finset Right} (h : Tidy B) : Tidy (B.image Right.bar) := fun u hu k hk ne => by
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
  have := h _ hu' _ hk' fun e => ne (congrArg _ e)
  simpa [Right.bar] using this

/-- **Pairs made in the same way are reflected to such pairs.** -/
theorem made_back {m : Both} (h : Made m) : Made (back m.1, rest m.2) := by
  induction h with
  | @pole B tidy =>
    rw [Match.pole, back_column, rest_tower]
    exact Made.pole (tidy_image tidy)
  | @raise b z m _ ih =>
    have : (back (raise b z m).1, rest (raise b z m).2) = raise b z.bar (back m.1, rest m.2) := Prod.ext (back_entry _ _ _ _) (rest_row _ _ _)
    rw [this]
    exact ih.raise _ _
  | zero =>
    have : (back (0 : Both).1, rest (0 : Both).2) = 0 := Prod.ext (map_zero _) (map_zero _)
    rw [this]
    exact Made.zero
  | @add m n _ _ h h' =>
    have : (back (m + n).1, rest (m + n).2) = (back m.1, rest m.2) + (back n.1, rest n.2) := Prod.ext (map_add _ _ _) (map_add _ _ _)
    rw [this]
    exact h.add h'
  | @smul k m _ h =>
    have : (back (k • m).1, rest (k • m).2) = conj k • (back m.1, rest m.2) := Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _)
    rw [this]
    exact h.smul _

/-- **A state that belongs to such a pair has no negative length.** -/
theorem made_pos {m : Both} (h : Made m) : 0 ≤ (product (back m.1) m.1).re := by
  have := gap_none (made_back h) h
  rw [gap_eq, sub_eq_zero] at this
  rw [this]
  exact rest_pos _

#print axioms facing_facing
#print axioms bar_empty
#print axioms bar_wipe
#print axioms close_bar
#print axioms meet_bar
#print axioms bar_void
#print axioms hc
#print axioms cc
#print axioms bar_null
#print axioms back_state
#print axioms calm_wave
#print axioms back_vac
#print axioms calm_still
#print axioms back_entry
#print axioms calm_add
#print axioms turning_mark
#print axioms marks_every
#print axioms reflect_reflect
#print axioms turning_turning
#print axioms big_turning
#print axioms turning_blank
#print axioms rest_lift
#print axioms rest_row
#print axioms rest_pos
#print axioms bar_inj
#print axioms conj_ratio
#print axioms conj_part
#print axioms not_image
#print axioms back_column
#print axioms calm_pile
#print axioms turnover_signs
#print axioms powerset_bar
#print axioms rest_tower
#print axioms tidy_image
#print axioms made_back
#print axioms made_pos
end Conjugate
