import Choices

/- Pairs of states, one of the theory with all four entries and one of the positive space, that are made in the same way. Matched pairs have matching overlaps. -/
namespace Match
open Swaps Weave Fused Relations Poles Column Pile Stage Choices

/-- A state of the theory together with a state of the positive space. -/
abbrev Both := State × Stand

/-- The difference of the overlaps. -/
noncomputable def gap : Both →ₗ[ℂ] Both →ₗ[ℂ] ℂ := (product.comp (LinearMap.fst ℂ State Stand)).compl₂ (LinearMap.fst ℂ State Stand) - (scale.comp (LinearMap.snd ℂ State Stand)).compl₂ (LinearMap.snd ℂ State Stand)

theorem gap_eq (m n : Both) : gap m n = product m.1 n.1 - scale m.2 n.2 := rfl

/-- An operator of the first row on both sides. -/
noncomputable def raise (b : Bool) (z : Right) : Both →ₗ[ℂ] Both := (entry false b z).prodMap (row b z)

/-- An operator that takes a letter of the first row away on both sides. -/
noncomputable def fall (b : Bool) (y : Right) : Both →ₗ[ℂ] Both := (lower false b y).prodMap (unrow b y)

theorem gap_comm (m n : Both) : gap m n = gap n m := by rw [gap_eq, gap_eq, product_comm, scale_comm]

theorem gap_raise (b : Bool) (z : Right) (m n : Both) : gap (raise b z m) n = gap m (fall b z n) := by
  rw [gap_eq, gap_eq]
  simp only [raise, fall, LinearMap.prodMap_apply, product_entry, scale_row]

theorem gap_raise' (b : Bool) (z : Right) (m n : Both) : gap m (raise b z n) = gap (fall b z m) n := by rw [gap_comm, gap_raise, gap_comm]

/-- The rule for taking letters of the first row away, in the positive space. -/
theorem unrow_row (b d : Bool) (y z : Right) (x : Stand) : unrow b y (row d z x) = ((y.1 + z.1) ^ 2 / ((y.1 + z.1) ^ 2 - 1)) • row d z (unrow b y x) + if b = d then ((y.1 + z.1) / ((y.1 + z.1) ^ 2 - 1)) • ∑ c, row c z (unrow c y x) else 0 := by
  have n0 := sum_ne y z
  have n1 := sum_ne' y z
  have n2 := dist_ne y z
  induction x using stand_every with
  | zero => simp
  | add x x' h h' =>
    simp only [map_add, h, h', Fintype.sum_bool]
    split_ifs <;> module
  | one e r =>
    have a : along (y, true) ((z, true) :: e) = (y.1 + z.1) / (y.1 + z.1 - 1) * along (y, true) e := by rw [along_cons, factor, if_pos rfl]
    have c : (near y).1 + (near z).1 + 1 = y.1 + z.1 + 1 := rfl
    simp only [Fintype.sum_bool, row_lift, unrow_lift, map_smul, drop_add, a, c, square]
    cases b <;> cases d <;> simp only [reduceCtorEq, if_true, if_false, add_zero, map_add, map_smul, Bool.not_true, Bool.not_false] <;> match_scalars <;> field_simp <;> ring

theorem fall_raise (b d : Bool) (y z : Right) (m : Both) : fall b y (raise d z m) = ((y.1 + z.1) ^ 2 / ((y.1 + z.1) ^ 2 - 1)) • raise d z (fall b y m) + if b = d then ((y.1 + z.1) / ((y.1 + z.1) ^ 2 - 1)) • ∑ c, raise c z (fall c y m) else 0 := by
  have n0 := sum_ne y z
  have n1 := sum_ne' y z
  have n2 := dist_ne y z
  obtain ⟨q, x⟩ := m
  refine Prod.ext ?_ ?_
  · simp only [raise, fall, LinearMap.prodMap_apply, exchange, Fintype.sum_bool, square]
    cases b <;> cases d <;> simp only [reduceCtorEq, if_true, if_false, add_zero, Prod.fst_add, Prod.smul_fst] <;> match_scalars <;> field_simp <;> ring
  · simp only [raise, fall, LinearMap.prodMap_apply, unrow_row, Fintype.sum_bool]
    split_ifs <;> rfl

variable [DecidableEq Right]

/-- A column with its tower. -/
noncomputable def pole (B : Finset Right) : Both := (column B, tower B)

theorem fall_first (B : Finset Right) (y : Right) : fall false y (pole B) = fade B y • pole B := Prod.ext (lower_first B y).1 (tower_first B y)

theorem fall_second (B : Finset Right) (tidy : Tidy B) (y : Right) : fall true y (pole B) = fade B y • ∑ u ∈ B, (2 * weight B u / (y.1 + u.1 - 1)) • raise true u (pole (B.erase u)) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, Prod.fst_sum]
    exact lower_upper B y
  · rw [Prod.smul_snd, Prod.snd_sum]
    exact tower_second B tidy y

/-- **One letter less.** -/
theorem step (B : Finset Right) {b : Right} (hb : b ∉ B) (tidy : Tidy (insert b B)) : raise false (up b) (pole (insert b B)) = pole B +
    raise true (up b) (ratio B b.1 • raise true b (pole B) + ∑ u ∈ B, (2 * weight B u / (b.1 - u.1)) • raise true u (pole (insert b (B.erase u)))) := by
  refine Prod.ext ?_ ?_
  · have d := determinant b (column B)
    rw [← column_insert hb, off_column B hb, sub_eq_iff_eq_add] at d
    simp only [raise, pole, LinearMap.prodMap_apply, Prod.fst_add, Prod.smul_fst, Prod.fst_sum, d]
  · have d := tower_step B hb tidy
    simp only [raise, pole, LinearMap.prodMap_apply, Prod.snd_add, Prod.smul_snd, Prod.snd_sum, d]

/-- Pairs that are made in the same way: columns with their towers, letters of the first row in front, and combinations. -/
inductive Made : Both → Prop
  | pole {B : Finset Right} : Tidy B → Made (pole B)
  | raise (b : Bool) (z : Right) {m : Both} : Made m → Made (raise b z m)
  | zero : Made 0
  | add {m n : Both} : Made m → Made n → Made (m + n)
  | smul (k : ℂ) {m : Both} : Made m → Made (k • m)

theorem Made.sum {κ : Type*} (s : Finset κ) (f : κ → Both) (h : ∀ i ∈ s, Made (f i)) : Made (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Made.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq Right] in
theorem Tidy.subset {S T : Finset Right} (h : Tidy T) (s : S ⊆ T) : Tidy S := fun u hu k hk => h u (s hu) k (s hk)

/-- Taking a letter away leads from pairs made in the same way to such pairs. -/
theorem Made.fall {m : Both} (h : Made m) : ∀ (b : Bool) (y : Right), Made (Match.fall b y m) := by
  induction h with
  | @pole B tidy =>
    intro b y
    cases b
    · rw [fall_first]
      exact (Made.pole tidy).smul _
    · rw [fall_second B tidy]
      exact (Made.sum _ _ fun u _ => ((Made.pole (Tidy.subset tidy (Finset.erase_subset _ _))).raise _ _).smul _).smul _
  | raise d z _ ih =>
    intro b y
    rw [fall_raise]
    refine (((ih b y).raise _ _).smul _).add ?_
    split_ifs
    · exact (Made.sum _ _ fun c _ => (ih c y).raise _ _).smul _
    · exact Made.zero
  | zero => intro b y; rw [map_zero]; exact Made.zero
  | add _ _ h h' => intro b y; rw [map_add]; exact (h b y).add (h' b y)
  | smul k _ h => intro b y; rw [map_smul]; exact (h b y).smul k

omit [DecidableEq Right] in
theorem fade_ne (B : Finset Right) (y : Right) : fade B y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => div_ne_zero (sum_ne y k) (dist_ne y k)

theorem gap_empty (B : Finset Right) : gap (pole ∅) (pole B) = 0 := by
  have : product vac (column B) = 1 := by
    induction B using Finset.induction_on with
    | empty => rw [column_empty, vac, product_state]; simp [Entries.meet_bare]
    | insert z B h ih => rw [column_insert h, product_comm, product_entry, product_comm, lower_vac, if_pos rfl, ih]
  rw [gap_eq]
  simp only [pole, column_empty, tower_empty, this, ground_tower, sub_self]

/-- **A column and its tower overlap in the same way with pairs made in the same way.** -/
theorem pole_gap (k : ℕ) : ∀ B : Finset Right, B.card = k → Tidy B → ∀ n, Made n → gap (pole B) n = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro B hk tidy n hn
    induction hn with
    | zero => exact map_zero _
    | add _ _ h h' => rw [map_add, h, h', add_zero]
    | smul a _ h => rw [map_smul, h, smul_zero]
    | @raise b z m hm h =>
      rw [gap_raise']
      cases b
      · rw [fall_first, map_smul, LinearMap.smul_apply, h, smul_zero]
      · rw [fall_second B tidy, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
        intro u hu
        rw [map_smul, LinearMap.smul_apply, gap_raise, ih _ (hk ▸ Finset.card_erase_lt_of_mem hu) _ rfl (Tidy.subset tidy (Finset.erase_subset _ _)) _ (hm.fall _ _), smul_zero]
    | @pole D tD =>
      rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · exact gap_empty D
      · obtain ⟨C, hC, rfl⟩ : ∃ C, b ∉ C ∧ insert b C = B := ⟨B.erase b, Finset.notMem_erase b B, Finset.insert_erase hb⟩
        have hD : Made (pole D) := Made.pole tD
        have card : (insert b C).card = C.card + 1 := Finset.card_insert_of_notMem hC
        have tC : Tidy C := Tidy.subset tidy (Finset.subset_insert _ _)
        have s := congrArg (fun m => gap m (pole D)) (step C hC tidy)
        simp only [gap_raise, fall_first, map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply] at s
        rw [ih _ (by omega) C rfl tC _ hD, ih _ (by omega) C rfl tC _ ((hD.fall _ _).fall _ _), Finset.sum_eq_zero, smul_zero, add_zero, add_zero] at s
        · exact (smul_eq_zero.mp s).resolve_left (fade_ne D _)
        · intro u hu
          have c : (insert b (C.erase u)).card = C.card := by
            rw [Finset.card_insert_of_notMem fun m => hC (Finset.mem_of_mem_erase m), Finset.card_erase_add_one hu]
          rw [ih _ (by omega) _ c (Tidy.subset tidy (Finset.insert_subset_insert b (Finset.erase_subset _ _))) _ ((hD.fall _ _).fall _ _), smul_zero]

/-- **Pairs that are made in the same way overlap in the same way.** -/
theorem gap_none {m n : Both} (hm : Made m) (hn : Made n) : gap m n = 0 := by
  induction hm generalizing n with
  | pole tidy => exact pole_gap _ _ rfl tidy _ hn
  | raise b z _ h => rw [gap_raise, h (hn.fall _ _)]
  | zero => simp
  | add _ _ h h' => rw [map_add, LinearMap.add_apply, h hn, h' hn, add_zero]
  | smul k _ h => rw [map_smul, LinearMap.smul_apply, h hn, smul_zero]

#print axioms gap_eq
#print axioms gap_comm
#print axioms gap_raise
#print axioms gap_raise'
#print axioms unrow_row
#print axioms fall_raise
#print axioms fall_first
#print axioms fall_second
#print axioms step
#print axioms Made.sum
#print axioms Tidy.subset
#print axioms Made.fall
#print axioms fade_ne
#print axioms gap_empty
#print axioms pole_gap
#print axioms gap_none
end Match
