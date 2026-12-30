import Stage
import Column

/- States of the positive space that behave like columns. For each choice of some of the points there is one term: the chosen points carry pairs of letters, the others only a sign in the list. -/
namespace Choices
open Swaps Weave Fused Relations Poles Column Pile Stage

variable [DecidableEq Right]

/-- The signed points of a choice. -/
noncomputable def signs (S T : Finset Right) : List (Right × Bool) := (S.toList.map fun z => (z, true)) ++ T.toList.map fun z => (up z, false)

theorem signs_in {S T : Finset Right} {z : Right} (h : z ∉ S) : (signs (insert z S) T).Perm ((z, true) :: signs S T) := by
  have := ((Finset.toList_insert h).map fun z => (z, true)).append_right (T.toList.map fun z => (up z, false))
  simpa [signs] using this

theorem signs_out {S T : Finset Right} {z : Right} (h : z ∉ T) : (signs S (insert z T)).Perm ((up z, false) :: signs S T) := by
  have := ((Finset.toList_insert h).map fun z => (up z, false)).append_left (S.toList.map fun z => (z, true))
  refine this.trans ?_
  simp [signs]

/-- The coefficient of a choice. -/
noncomputable def part (S T : Finset Right) : ℂ := ∏ i ∈ S, ratio T i.1

/-- What one more point among the others changes. -/
noncomputable def tail (S : Finset Right) (z : Right) : ℂ := ∏ i ∈ S, (i.1 - z.1 - 2) / (i.1 - z.1)

theorem part_in {S T : Finset Right} {z : Right} (h : z ∉ S) : part (insert z S) T = ratio T z.1 * part S T := Finset.prod_insert h

theorem part_out {S T : Finset Right} {z : Right} (h : z ∉ T) : part S (insert z T) = tail S z * part S T := by
  rw [part, part, tail, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => ratio_insert h _

theorem ratio_split {B S : Finset Right} (h : S ⊆ B) (t : ℂ) : ratio (B \ S) t * ratio S t = ratio B t := Finset.prod_sdiff h

/-- The coefficient of a choice when one chosen point is taken out. -/
theorem part_hole {B S : Finset Right} {u : Right} (hS : S ⊆ B.erase u) : part (insert u S) (B.erase u \ S) * weight (insert u S) u = weight B u * part S (B.erase u \ S) := by
  have h : u ∉ S := fun m => Finset.notMem_erase u B (hS m)
  rw [part_in h, weight_new h, weight_eq, ← ratio_split hS]
  ring

/-- The state that behaves like a column. -/
noncomputable def tower (B : Finset Right) : Stand := ∑ S ∈ B.powerset, part S (B \ S) • lift (signs S (B \ S)) (pile S)

/-- The empty state. -/
noncomputable def ground : Stand := lift [] still

theorem tower_empty : tower ∅ = ground := by simp [tower, part, signs, ground]

omit [DecidableEq Right] in
theorem ground_lift (e : List (Right × Bool)) (q : Wave) : scale ground (lift e q) = couple still q := by rw [ground, scale_lift, weave, List.map_nil, List.prod_nil, one_mul]

omit [DecidableEq Right] in
theorem still_across (z : Wide) (q : Wave) : couple still (add true z q) = 0 := by
  obtain ⟨s, rfl⟩ := wave_surjective q
  rw [still, add_wave, couple_wave, Ledger.pair_bare, Ledger.clear_put]
  simp

omit [DecidableEq Right] in
theorem still_still : couple still still = 1 := by rw [still, couple_wave, Ledger.pair_bare]; simp [Ledger.clear, bare, Ledger.cleared]

/-- What a tower leaves with the empty state. -/
theorem ground_tower (B : Finset Right) : scale ground (tower B) = 1 := by
  rw [tower, map_sum, Finset.sum_eq_single ∅]
  · simp [ground_lift, part, still_still]
  · intro S _ ne
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr ne
    rw [map_smul, ground_lift, ← Finset.insert_erase hz, pile_insert (Finset.notMem_erase z S), twin, still_across, smul_zero]
  · intro h
    exact absurd (Finset.empty_mem_powerset B) h

/-- Choices with a chosen point are points with choices of the rest. -/
theorem holes {M : Type*} [AddCommMonoid M] (B : Finset Right) (f : Finset Right → Right → M) : ∑ S ∈ B.powerset, ∑ u ∈ S, f S u = ∑ u ∈ B, ∑ S ∈ (B.erase u).powerset, f (insert u S) u := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1.erase p.2⟩) (fun p _ => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨hp.1 hp.2, Finset.erase_subset_erase _ hp.1⟩
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨Finset.insert_subset hp.1 (hp.2.trans (Finset.erase_subset _ _)), Finset.mem_insert_self _ _⟩
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    simp [Finset.insert_erase hp.2]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    have : p.1 ∉ p.2 := fun m => Finset.notMem_erase p.1 B (hp.2 m)
    simp [Finset.erase_insert this]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    simp [Finset.insert_erase hp.2]

theorem sdiff_hole (B S : Finset Right) (u : Right) : B \ insert u S = B.erase u \ S := by
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  tauto

/-- What a letter taken away gives with the signs of a choice. -/
theorem along_signs {B S : Finset Right} (h : S ⊆ B) (y : Right) : along (y, true) (signs S (B \ S)) * thin S y = fade B y := by
  have a : along (y, true) (signs S (B \ S)) = (∏ k ∈ S, (y.1 + k.1) / (y.1 + k.1 - 1)) * ∏ k ∈ B \ S, (y.1 + k.1) / (y.1 + k.1 + 1) := by
    rw [along, signs, List.map_append, List.prod_append, List.map_map, List.map_map, ← Finset.prod_map_toList, ← Finset.prod_map_toList]
    congr 2
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, factor, up, reduceCtorEq, if_false]
    congr 1 <;> ring
  have b : (∏ k ∈ S, (y.1 + k.1) / (y.1 + k.1 - 1)) * thin S y = fade S y := by
    rw [thin, fade, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have := sum_ne' y k
    have := dist_ne y k
    field_simp
  have c : (∏ k ∈ B \ S, (y.1 + k.1) / (y.1 + k.1 + 1)) * fade S y = fade B y := Finset.prod_sdiff h
  rw [a, mul_right_comm, b, mul_comm, c]

/-- **A letter `T^{11}` taken away from a tower.** -/
theorem tower_first (B : Finset Right) (y : Right) : unrow false y (tower B) = fade B y • tower B := by
  rw [tower, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [map_smul, unrow_lift, drop_first, map_smul, smul_smul (along _ _), along_signs (Finset.mem_powerset.mp hS), smul_comm]

/-- **A letter `T^{12}` taken away from a tower.** -/
theorem tower_second (B : Finset Right) (tidy : Tidy B) (y : Right) : unrow true y (tower B) = fade B y • ∑ u ∈ B, (2 * weight B u / (y.1 + u.1 - 1)) • row true u (tower (B.erase u)) := by
  have l : unrow true y (tower B) = fade B y • ∑ S ∈ B.powerset, ∑ u ∈ S, (part S (B \ S) * (2 * weight S u / (y.1 + u.1 - 1))) • lift (signs S (B \ S)) (add true (near u) (pile (S.erase u))) := by
    rw [tower, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hB := Finset.mem_powerset.mp hS
    rw [map_smul, unrow_lift, drop_second S (fun u hu k hk => tidy u (hB hu) k (hB hk)), map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, smul_smul, smul_smul, smul_smul, ← along_signs hB y]
    congr 1
    ring
  rw [l, holes B fun S u => (part S (B \ S) * (2 * weight S u / (y.1 + u.1 - 1))) • lift (signs S (B \ S)) (add true (near u) (pile (S.erase u)))]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tower, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS := Finset.mem_powerset.mp hS
  have h : u ∉ S := fun m => Finset.notMem_erase u B (hS m)
  rw [map_smul, row_lift, sdiff_hole, Finset.erase_insert h, lift_perm (signs_in h), smul_smul]
  congr 1
  linear_combination (2 / (y.1 + u.1 - 1)) * part_hole hS

omit [DecidableEq Right] in
/-- A point one step on with both signs does not matter. -/
theorem row_cancel (c : Bool) {b : Right} {e d : List (Right × Bool)} (h : e.Perm ((up b, false) :: d)) (q : Wave) : row c (up b) (lift e q) = lift d (add c (near (up b)) q) := by
  rw [row_lift, lift_perm (h.cons _), lift_cancel]

omit [DecidableEq Right] in
theorem tail_pass {S : Finset Right} {b : Right} (h : ∀ i ∈ S, i.1.im ≠ b.1.im) : tail S b * pass S (up b).1 = 1 := by
  rw [tail, pass, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i hi => ?_
  obtain ⟨n0, -, -, -⟩ := offs (h i hi)
  obtain ⟨-, -, -, n2⟩ := offs (h i hi).symm
  have e : (up b).1 = b.1 + 1 := rfl
  have a : b.1 + 1 - i.1 - 1 = -(i.1 - b.1) := by ring
  have c : i.1 - b.1 - 2 = -(b.1 - i.1 + 2) := by ring
  have d : b.1 + 1 - i.1 + 1 = b.1 - i.1 + 2 := by ring
  rw [e, a, c, d]
  field_simp

/-- **A letter `T^{11}` one step on, in front of a tower.** -/
theorem tower_step (B : Finset Right) {b : Right} (hb : b ∉ B) (tidy : Tidy (insert b B)) : row false (up b) (tower (insert b B)) = tower B +
    row true (up b) (ratio B b.1 • row true b (tower B) + ∑ u ∈ B, (2 * weight B u / (b.1 - u.1)) • row true u (tower (insert b (B.erase u)))) := by
  have far : ∀ i ∈ B, i.1.im ≠ b.1.im := fun i hi => tidy i (Finset.mem_insert_of_mem hi) b (Finset.mem_insert_self _ _) fun e => hb (e ▸ hi)
  -- terms in which the new point is not chosen
  have out : ∀ S ∈ B.powerset, part S (insert b B \ S) • row false (up b) (lift (signs S (insert b B \ S)) (pile S)) = part S (B \ S) • lift (signs S (B \ S)) (pile S) +
      ∑ u ∈ S, (tail S b * part S (B \ S) * (2 * weight S u / (b.1 - u.1 + 2))) • lift (signs S (B \ S)) (add true (near (up b)) (add true (near u) (pile (S.erase u)))) := fun S hS => by
    have hS := Finset.mem_powerset.mp hS
    have bS : b ∉ S := fun m => hb (hS m)
    have bT : b ∉ B \ S := fun m => hb (Finset.sdiff_subset m)
    have tS : Tidy S := fun u hu k hk => tidy u (Finset.mem_insert_of_mem (hS hu)) k (Finset.mem_insert_of_mem (hS hk))
    have e : (near (up b)).1 = b.1 + 1 := rfl
    rw [Finset.insert_sdiff_of_notMem _ bS, row_cancel false (signs_out bT), part_out bT, along_pile S tS, map_add, map_sum, smul_add, map_smul, smul_smul, Finset.smul_sum]
    · congr 1
      · congr 1
        have := tail_pass fun i hi => far i (hS hi)
        rw [show (near (up b)).1 = (up b).1 from rfl]
        linear_combination part S (B \ S) * this
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_smul, smul_smul, e, show b.1 + 1 - u.1 + 1 = b.1 - u.1 + 2 by ring]
    · intro u hu
      obtain ⟨-, -, n1, n2⟩ := offs (far u (hS hu)).symm
      rw [e, show b.1 + 1 - u.1 = b.1 - u.1 + 1 by ring, show b.1 - u.1 + 1 + 1 = b.1 - u.1 + 2 by ring]
      exact ⟨n1, n2⟩
  -- terms in which the new point is chosen
  have inn : ∀ S ∈ B.powerset, part (insert b S) (insert b B \ insert b S) • row false (up b) (lift (signs (insert b S) (insert b B \ insert b S)) (pile (insert b S))) =
      (ratio B b.1 * part S (B \ S)) • lift ((up b, true) :: (b, true) :: signs S (B \ S)) (add true (near (up b)) (add true (near b) (pile S))) +
      ∑ u ∈ S, (ratio (B \ S) b.1 * part S (B \ S) * (2 * weight S u / (b.1 - u.1))) • lift ((up b, true) :: (b, true) :: signs S (B \ S)) (add true (near (up b)) (add true (near u) (pile (insert b (S.erase u))))) := fun S hS => by
    have hS := Finset.mem_powerset.mp hS
    have bS : b ∉ S := fun m => hb (hS m)
    have tS : Tidy (insert b S) := fun u hu k hk => tidy u (Finset.insert_subset_insert b hS hu) k (Finset.insert_subset_insert b hS hk)
    have e : insert b B \ insert b S = B \ S := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · tauto
      · exact fun h => ⟨Or.inr h.1, fun m => m.elim (fun e => hb (e ▸ h.1)) h.2⟩
    have n : (near (up b)).1 - b.1 = 1 := by simp only [near, up]; ring
    have k0 : ((1 : ℂ) - 1) / (1 + 1) = 0 := by norm_num
    have k1 : (2 : ℂ) / (1 + 1) = 1 := by norm_num
    rw [e, part_in bS, row_lift, lift_perm ((signs_in bS).cons _), pile_insert bS, along_twin (by rw [n]; exact one_ne_zero) (by rw [n]; norm_num), n, k0, k1, zero_smul, zero_add, one_smul, half_pile S bS tS, map_add, map_add, map_smul, map_smul, smul_add, smul_smul, map_sum, map_sum, Finset.smul_sum]
    congr 1
    · rw [← ratio_split hS b.1]
      congr 1
      ring
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, map_smul, smul_smul]
  have left : row false (up b) (tower (insert b B)) = tower B +
      ∑ u ∈ B, ∑ S ∈ (B.erase u).powerset, (tail (insert u S) b * part (insert u S) (B \ insert u S) * (2 * weight (insert u S) u / (b.1 - u.1 + 2))) • lift (signs (insert u S) (B \ insert u S)) (add true (near (up b)) (add true (near u) (pile ((insert u S).erase u)))) +
      (∑ S ∈ B.powerset, (ratio B b.1 * part S (B \ S)) • lift ((up b, true) :: (b, true) :: signs S (B \ S)) (add true (near (up b)) (add true (near b) (pile S))) +
      ∑ u ∈ B, ∑ S ∈ (B.erase u).powerset, (ratio (B \ insert u S) b.1 * part (insert u S) (B \ insert u S) * (2 * weight (insert u S) u / (b.1 - u.1))) • lift ((up b, true) :: (b, true) :: signs (insert u S) (B \ insert u S)) (add true (near (up b)) (add true (near u) (pile (insert b ((insert u S).erase u)))))) := by
    rw [← holes B fun S u => (tail S b * part S (B \ S) * (2 * weight S u / (b.1 - u.1 + 2))) • lift (signs S (B \ S)) (add true (near (up b)) (add true (near u) (pile (S.erase u)))),
      ← holes B fun S u => (ratio (B \ S) b.1 * part S (B \ S) * (2 * weight S u / (b.1 - u.1))) • lift ((up b, true) :: (b, true) :: signs S (B \ S)) (add true (near (up b)) (add true (near u) (pile (insert b (S.erase u))))),
      ← Finset.sum_add_distrib, ← Finset.sum_congr rfl inn, tower, tower, ← Finset.sum_add_distrib, ← Finset.sum_congr rfl out, Finset.sum_powerset_insert hb, map_add, map_sum, map_sum]
    simp only [map_smul]
  have mid : ratio B b.1 • row true (up b) (row true b (tower B)) = ∑ S ∈ B.powerset, (ratio B b.1 * part S (B \ S)) • lift ((up b, true) :: (b, true) :: signs S (B \ S)) (add true (near (up b)) (add true (near b) (pile S))) := by
    rw [tower, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul, map_smul, row_lift, row_lift, smul_smul]
  rw [left, add_assoc, map_add, map_smul, mid, map_sum]
  congr 1
  rw [add_left_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have bu : b ∉ B.erase u := fun m => hb (Finset.mem_of_mem_erase m)
  obtain ⟨n0, -, -, n2⟩ := offs (far u hu).symm
  have n0' := (offs (far u hu)).1
  rw [map_smul, tower, Finset.sum_powerset_insert bu, map_add, map_add, smul_add, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hS := Finset.mem_powerset.mp hS
    have uS : u ∉ S := fun m => Finset.notMem_erase u B (hS m)
    have bS : b ∉ S := fun m => bu (hS m)
    have bT : b ∉ B.erase u \ S := fun m => bu (Finset.sdiff_subset m)
    have t : tail (insert u S) b = (u.1 - b.1 - 2) / (u.1 - b.1) * tail S b := Finset.prod_insert uS
    rw [map_smul, map_smul, row_lift, sdiff_hole, Finset.erase_insert uS, Finset.insert_sdiff_of_notMem _ bS, row_cancel true (((signs_out bT).cons _).trans (List.Perm.swap _ _ _)), lift_perm (signs_in uS), part_out bT, smul_smul, t]
    congr 1
    have := part_hole hS
    have e : (u.1 - b.1 - 2) / (u.1 - b.1) = (b.1 - u.1 + 2) / (b.1 - u.1) := by
      field_simp
      ring
    rw [e]
    field_simp
    linear_combination tail S b * this
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hS := Finset.mem_powerset.mp hS
    have uS : u ∉ S := fun m => Finset.notMem_erase u B (hS m)
    have bS : b ∉ S := fun m => bu (hS m)
    have e : insert b (B.erase u) \ insert b S = B.erase u \ S := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · tauto
      · exact fun h => ⟨Or.inr h.1, fun m => m.elim (fun e => bu (e ▸ h.1)) h.2⟩
    rw [map_smul, map_smul, row_lift, row_lift, sdiff_hole, Finset.erase_insert uS, e, part_in bS, lift_perm (((signs_in uS).cons _).cons _), lift_perm (((signs_in bS).cons _).cons _), lift_perm ((List.Perm.swap (b, true) (u, true) _).cons _), smul_smul]
    congr 1
    linear_combination (2 * ratio (B.erase u \ S) b.1 / (b.1 - u.1)) * part_hole hS

#print axioms signs_in
#print axioms signs_out
#print axioms part_in
#print axioms part_out
#print axioms ratio_split
#print axioms part_hole
#print axioms tower_empty
#print axioms ground_lift
#print axioms still_across
#print axioms still_still
#print axioms ground_tower
#print axioms holes
#print axioms sdiff_hole
#print axioms along_signs
#print axioms tower_first
#print axioms tower_second
#print axioms row_cancel
#print axioms tail_pass
#print axioms tower_step
end Choices
