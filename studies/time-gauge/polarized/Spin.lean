import Evenly
import Words

/- **The charge of a turning wave.** A rotation about the axis changes the two directions of every wave. Its generator is symmetric, and a row of `N` turning waves is an eigenstate of it with the value `2 N`. So rows with different numbers of waves are orthogonal. To take a wave away changes the charge by at most two. -/
namespace Spin
open Swaps Mirror Weave Entries Reorder Relations Conjugate Circular Evenly Glide Words
open scoped ComplexConjugate InnerProductSpace

/-- How a direction turns: the first into the second, and the second into the first with the opposite sign. -/
noncomputable def way (c : Bool) : ℂ := if c then -Complex.I else Complex.I

theorem way_not (c : Bool) : way (!c) = -way c := by cases c <;> simp [way]

theorem way_conj (c : Bool) : conj (way c) = -way c := by cases c <;> simp [way]

/-- The generator of rotations on a script. -/
noncomputable def turned : Word Place → Acts
  | [] => 0
  | ((z, c), d) :: r => put ((z, c), d) (turned r) + way c • word (((z, !c), d) :: r) + way d • word (((z, c), !d) :: r)

/-- The same for combinations. -/
noncomputable def whirl : Acts →ₗ[ℂ] Acts := spread turned

theorem whirl_bare : whirl bare = 0 := by simp [whirl, bare, turned]

theorem whirl_put (z : Right) (c d : Bool) (s : Acts) : whirl (put ((z, c), d) s) = put ((z, c), d) (whirl s) + way c • put ((z, !c), d) s + way d • put ((z, c), !d) s := by
  induction s using every with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx']; module
  | mul k x hx => simp only [map_smul, hx]; module
  | one w => simp [whirl, turned]

/-- To take a wave away turns with the wave. -/
theorem whirl_wipe (y : ℂ) (s : Acts) : ∀ a b : Bool, whirl (wipe a b y s) = wipe a b y (whirl s) + way a • wipe (!a) b y s + way b • wipe a (!b) y s := by
  induction s using every with
  | zero => intro a b; simp
  | add x x' hx hx' => intro a b; simp only [map_add, hx, hx']; module
  | mul k x hx => intro a b; simp only [map_smul, hx]; module
  | one w =>
    induction w with
    | nil =>
      intro a b
      show whirl (wipe a b y bare) = wipe a b y (whirl bare) + way a • wipe (!a) b y bare + way b • wipe a (!b) y bare
      cases a <;> cases b <;> simp [whirl_bare, way]
    | cons l r ih =>
      obtain ⟨⟨z, c⟩, d⟩ := l
      intro a b
      rw [← put_word, whirl_put]
      simp only [wipe_put, map_add, map_smul, Fintype.sum_bool, whirl_put, ih]
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp only [Bool.not_true, Bool.not_false, if_true, if_false, reduceCtorEq, map_add, map_smul, whirl_put, ih, way, map_zero] <;> module

theorem close_whirl (s : Acts) : close (whirl s) = 0 := by
  induction s using every with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx', add_zero]
  | mul k x hx => simp only [map_smul, hx, smul_zero]
  | one w =>
    induction w with
    | nil => show close (whirl bare) = 0; rw [whirl_bare, map_zero]
    | cons l r ih =>
      obtain ⟨⟨z, c⟩, d⟩ := l
      rw [← put_word, whirl_put]
      simp only [map_add, map_smul, close_put, ih]
      cases c <;> cases d <;> simp [way]

/-- The generator goes over to the other side with the opposite sign. -/
theorem meet_whirl (s : Acts) : ∀ t : Acts, meet (whirl s) t = -meet s (whirl t) := by
  induction s using every with
  | zero => intro t; simp
  | add x x' hx hx' => intro t; simp only [map_add, LinearMap.add_apply, hx, hx']; ring
  | mul k x hx => intro t; simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]; ring
  | one w =>
    induction w with
    | nil =>
      intro t
      show meet (whirl bare) t = -meet bare (whirl t)
      rw [whirl_bare, meet_bare, close_whirl]
      simp
    | cons l r ih =>
      obtain ⟨⟨z, c⟩, d⟩ := l
      intro t
      rw [← put_word, whirl_put]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, meet_put, ih, whirl_wipe, smul_eq_mul]
      ring

theorem whirl_void {x : Acts} (h : Void x) : Void (whirl x) := fun t => by
  have := meet_whirl t x
  rw [h] at this
  exact neg_eq_zero.mp this.symm

/-- **The generator of rotations** on the states. -/
noncomputable def charge : Waves →ₗ[ℂ] Waves := voids.mapQ voids whirl fun _ h => whirl_void h

theorem charge_state (s : Acts) : charge (state s) = state (whirl s) := rfl

theorem bar_whirl (s : Acts) : bar facing (whirl s) = -whirl (bar facing s) := by
  induction s using every with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, bar_add, hx, hx']; module
  | mul k x hx => simp only [map_smul, bar_smul, hx]; module
  | one w =>
    induction w with
    | nil => show bar facing (whirl bare) = -whirl (bar facing bare); rw [whirl_bare, bar_empty, whirl_bare]; simp
    | cons l r ih =>
      obtain ⟨⟨z, c⟩, d⟩ := l
      rw [← put_word, whirl_put]
      simp only [bar_add, bar_smul, bar_put, facing, whirl_put, ih, way_conj, map_neg]
      module

/-- It is symmetric. -/
theorem charge_symm (q r : Waves) : ⟪charge q, r⟫_ℂ = ⟪q, charge r⟫_ℂ := by
  obtain ⟨s, rfl⟩ := state_surjective q
  obtain ⟨t, rfl⟩ := state_surjective r
  show meet (bar facing (whirl s)) t = meet (bar facing s) (whirl t)
  rw [bar_whirl, map_neg, LinearMap.neg_apply, meet_whirl, neg_neg]

theorem charge_create (a b : Bool) (z : Right) (q : Waves) : charge (create a b z q) = create a b z (charge q) + way a • create (!a) b z q + way b • create a (!b) z q := by
  obtain ⟨s, rfl⟩ := state_surjective q
  exact congrArg state (whirl_put z a b s)

theorem charge_remove (a b : Bool) (y : Right) (q : Waves) : charge (remove a b y q) = remove a b y (charge q) + way a • remove (!a) b y q + way b • remove a (!b) y q := by
  obtain ⟨s, rfl⟩ := state_surjective q
  exact congrArg state (whirl_wipe y.1 s a b)

/-- The part with `u` twice raises the charge by two. -/
theorem charge_uu {T : Bool → Bool → Waves →ₗ[ℂ] Waves} (h : ∀ a b q, charge (T a b q) = T a b (charge q) + way a • T (!a) b q + way b • T a (!b) q) (q : Waves) : charge (uu (on T q)) = uu (on T (charge q)) + (2 : ℂ) • uu (on T q) := by
  simp only [uu, on, map_add, map_sub, map_smul, h, Bool.not_true, Bool.not_false, way, if_true, if_false, reduceCtorEq]
  match_scalars <;> first | ring1 | (ring_nf; done) | (ring_nf; simp only [Complex.I_sq]; done) | (ring_nf; simp only [Complex.I_sq]; ring1)

theorem charge_ub {T : Bool → Bool → Waves →ₗ[ℂ] Waves} (h : ∀ a b q, charge (T a b q) = T a b (charge q) + way a • T (!a) b q + way b • T a (!b) q) (q : Waves) : charge (ub (on T q)) = ub (on T (charge q)) := by
  simp only [ub, on, map_add, map_sub, map_smul, h, Bool.not_true, Bool.not_false, way, if_true, if_false, reduceCtorEq]
  match_scalars <;> ring

theorem charge_bu {T : Bool → Bool → Waves →ₗ[ℂ] Waves} (h : ∀ a b q, charge (T a b q) = T a b (charge q) + way a • T (!a) b q + way b • T a (!b) q) (q : Waves) : charge (bu (on T q)) = bu (on T (charge q)) := by
  simp only [bu, on, map_add, map_sub, map_smul, h, Bool.not_true, Bool.not_false, way, if_true, if_false, reduceCtorEq]
  match_scalars <;> ring

theorem charge_bb {T : Bool → Bool → Waves →ₗ[ℂ] Waves} (h : ∀ a b q, charge (T a b q) = T a b (charge q) + way a • T (!a) b q + way b • T a (!b) q) (q : Waves) : charge (bb (on T q)) = bb (on T (charge q)) - (2 : ℂ) • bb (on T q) := by
  simp only [bb, on, map_sub, map_smul, h, Bool.not_true, Bool.not_false, way, if_true, if_false, reduceCtorEq]
  match_scalars <;> first | ring1 | (ring_nf; done) | (ring_nf; simp only [Complex.I_sq]; done) | (ring_nf; simp only [Complex.I_sq]; ring1)

/-- **A row of `N` turning waves has the charge `2 N`.** -/
theorem charge_turning (a : Right) (N : ℕ) : charge (turning a N) = (2 * (N : ℂ)) • turning a N := by
  induction N with
  | zero =>
    show state (whirl bare) = _
    rw [whirl_bare, map_zero]
    simp
  | succ N ih =>
    have := charge_uu (T := fun c d => create c d (spot a N)) (fun a' b q => charge_create a' b _ q) (turning a N)
    rw [ih, uu_smul] at this
    show charge (uu (on (fun c d => create c d (spot a N)) (turning a N))) = _ • uu (on (fun c d => create c d (spot a N)) (turning a N))
    rw [this]
    push_cast
    module

/-- The states whose charges lie between `2 l` and `2 h`. -/
def band (l h : ℤ) : Submodule ℂ Waves := Submodule.span ℂ {v | ∃ k : ℤ, l ≤ k ∧ k ≤ h ∧ charge v = (2 * (k : ℂ)) • v}

theorem turning_band (a : Right) (N : ℕ) : turning a N ∈ band N N := Submodule.subset_span ⟨N, le_rfl, le_rfl, by rw [charge_turning]; push_cast; rfl⟩

theorem band_wide {l h l' h' : ℤ} (h1 : l' ≤ l) (h2 : h ≤ h') : band l h ≤ band l' h' :=
  Submodule.span_mono fun _ ⟨k, k1, k2, e⟩ => ⟨k, h1.trans k1, k2.trans h2, e⟩

theorem step_band {T : Bool → Bool → Waves →ₗ[ℂ] Waves} (h : ∀ a b q, charge (T a b q) = T a b (charge q) + way a • T (!a) b q + way b • T a (!b) q) {l m : ℤ} {v : Waves} (hv : v ∈ band l m) (a b : Bool) : T a b v ∈ band (l - 1) (m + 1) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, k1, k2, e⟩ := hv
    have p1 : uu (on T v) ∈ band (l - 1) (m + 1) := Submodule.subset_span ⟨k + 1, by omega, by omega, by rw [charge_uu h, e, uu_smul]; push_cast; module⟩
    have p2 : ub (on T v) ∈ band (l - 1) (m + 1) := Submodule.subset_span ⟨k, by omega, by omega, by rw [charge_ub h, e, ub_smul]⟩
    have p3 : bu (on T v) ∈ band (l - 1) (m + 1) := Submodule.subset_span ⟨k, by omega, by omega, by rw [charge_bu h, e, bu_smul]⟩
    have p4 : bb (on T v) ∈ band (l - 1) (m + 1) := Submodule.subset_span ⟨k - 1, by omega, by omega, by
      rw [charge_bb h, e, show bb (on T ((2 * (k : ℂ)) • v)) = (2 * (k : ℂ)) • bb (on T v) by simp only [bb, on, map_smul]; module]; push_cast; module⟩
    have := back_parts (on T v) a b
    rw [show T a b v = on T v a b from rfl, this]
    cases a <;> cases b
    · exact Submodule.smul_mem _ _ (add_mem (add_mem (add_mem p1 p4) p2) p3)
    · exact Submodule.smul_mem _ _ (sub_mem (sub_mem (add_mem p4 p2) p1) p3)
    · exact Submodule.smul_mem _ _ (sub_mem (sub_mem (add_mem p4 p3) p1) p2)
    · exact Submodule.smul_mem _ _ (sub_mem (sub_mem (add_mem p2 p3) p1) p4)
  | zero => rw [map_zero]; exact zero_mem _
  | add u u' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul k u _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem takes_band {l m : ℤ} {v : Waves} (hv : v ∈ band l m) (ℓ : List Letter) : takes ℓ v ∈ band (l - ℓ.length) (m + ℓ.length) := by
  induction ℓ with
  | nil => simpa using hv
  | cons x ℓ ih =>
    rw [takes_cons, List.length_cons]
    push_cast
    have := step_band (T := fun c d => remove c d x.2) (fun a b q => charge_remove a b _ q) ih x.1.1 x.1.2
    rwa [show l - ((ℓ.length : ℤ) + 1) = l - ℓ.length - 1 by ring, show m + ((ℓ.length : ℤ) + 1) = m + ℓ.length + 1 by ring]

/-- States with different charges are orthogonal. -/
theorem band_apart {l h l' h' : ℤ} (d : h < l') {u v : Waves} (hu : u ∈ band l h) (hv : v ∈ band l' h') : ⟪u, v⟫_ℂ = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, k1, k2, e⟩ := hu
      obtain ⟨k', k1', k2', e'⟩ := hv
      have s := charge_symm u v
      rw [e, e', inner_smul_left, inner_smul_right] at s
      have c : conj (2 * (k : ℂ)) = 2 * (k : ℂ) := by rw [show (2 * (k : ℂ)) = ((2 * k : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
      rw [c] at s
      have ne : (2 * (k : ℂ)) - 2 * k' ≠ 0 := by
        have : ((k - k' : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k - k' ≠ 0)
        intro z
        apply this
        push_cast
        linear_combination z / 2
      exact (mul_eq_zero.mp (show (2 * (k : ℂ) - 2 * k') * ⟪u, v⟫_ℂ = 0 by linear_combination s)).resolve_left ne
    | zero => exact inner_zero_right _
    | add v v' _ _ h h' => rw [inner_add_right, h, h', add_zero]
    | smul k v _ h => rw [inner_smul_right, h, mul_zero]
  | zero => exact inner_zero_left _
  | add v v' _ _ h h' => rw [inner_add_left, h, h', add_zero]
  | smul k v _ h => rw [inner_smul_left, h, mul_zero]

theorem sq_inner (x : Waves) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **The length of a sum over different numbers of waves.** Each term may spread over `n` charges on both sides. -/
theorem sum_bound {v : ℕ → Waves} {M n : ℕ} (hv : ∀ j : ℕ, v j ∈ band ((M : ℤ) + j - n) ((M : ℤ) + j + n)) (m : ℕ) : ‖∑ j ∈ Finset.range m, v j‖ ^ 2 ≤ (4 * n + 1) * ∑ j ∈ Finset.range m, ‖v j‖ ^ 2 := by
  let near : ℕ → ℕ → ℝ := fun j k => if j ≤ k + 2 * n ∧ k ≤ j + 2 * n then 1 else 0
  have near_symm : ∀ j k, near j k = near k j := fun j k => by simp only [near, and_comm]
  have near_pos : ∀ j k, 0 ≤ near j k := fun j k => by simp only [near]; split_ifs <;> norm_num
  have one : ∀ j k, ‖⟪v j, v k⟫_ℂ‖ ≤ near j k * ((‖v j‖ ^ 2 + ‖v k‖ ^ 2) / 2) := fun j k => by
    simp only [near]
    split_ifs with h
    · rw [one_mul]
      refine (norm_inner_le_norm _ _).trans ?_
      nlinarith [sq_nonneg (‖v j‖ - ‖v k‖)]
    · have : ⟪v j, v k⟫_ℂ = 0 := by
        rcases not_and_or.mp h with h | h
        · rw [← inner_conj_symm, band_apart (by omega) (hv k) (hv j), map_zero]
        · exact band_apart (by omega) (hv j) (hv k)
      rw [this, norm_zero, zero_mul]
  have count : ∀ k, ∑ j ∈ Finset.range m, near j k ≤ 4 * n + 1 := fun k => by
    simp only [near, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.range m).filter (fun j => j ≤ k + 2 * n ∧ k ≤ j + 2 * n) ⊆ Finset.Icc (k - 2 * n) (k + 2 * n) := fun j hj => by
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Icc]
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Icc] at this
    have : ((Finset.range m).filter (fun j => j ≤ k + 2 * n ∧ k ≤ j + 2 * n)).card ≤ 4 * n + 1 := by omega
    exact_mod_cast this
  have e : ((‖∑ j ∈ Finset.range m, v j‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ⟪v j, v k⟫_ℂ := by
    rw [sq_inner, sum_inner]
    exact Finset.sum_congr rfl fun j _ => inner_sum _ _ _
  calc ‖∑ j ∈ Finset.range m, v j‖ ^ 2 = ‖((‖∑ j ∈ Finset.range m, v j‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, near j k * ((‖v j‖ ^ 2 + ‖v k‖ ^ 2) / 2) := by
      rw [e]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => one j k))
    _ = ∑ k ∈ Finset.range m, (∑ j ∈ Finset.range m, near j k) * ‖v k‖ ^ 2 := by
      have split : ∀ j k, near j k * ((‖v j‖ ^ 2 + ‖v k‖ ^ 2) / 2) = near k j * ‖v j‖ ^ 2 / 2 + near j k * ‖v k‖ ^ 2 / 2 := fun j k => by rw [near_symm k j]; ring
      simp only [split, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun j k => near j k * ‖v k‖ ^ 2 / 2), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (4 * n + 1) * ∑ j ∈ Finset.range m, ‖v j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (count k) (sq_nonneg _)

/-- If the terms spread over one charge only, the squares of the lengths add up. -/
theorem sum_exact {v : ℕ → Waves} {M : ℕ} (hv : ∀ j : ℕ, v j ∈ band ((M : ℤ) + j) ((M : ℤ) + j)) (m : ℕ) : ‖∑ j ∈ Finset.range m, v j‖ ^ 2 = ∑ j ∈ Finset.range m, ‖v j‖ ^ 2 := by
  have e : ((‖∑ j ∈ Finset.range m, v j‖ ^ 2 : ℝ) : ℂ) = ((∑ j ∈ Finset.range m, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [sq_inner, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · exact (sq_inner _).symm
    · intro k _ ne
      rcases lt_or_gt_of_ne ne with l | l
      · rw [← inner_conj_symm, band_apart (by omega) (hv k) (hv j), map_zero]
      · exact band_apart (by omega) (hv j) (hv k)
    · exact fun h => absurd hj h
  exact_mod_cast e

#print axioms way_not
#print axioms way_conj
#print axioms whirl_bare
#print axioms whirl_put
#print axioms whirl_wipe
#print axioms close_whirl
#print axioms meet_whirl
#print axioms whirl_void
#print axioms charge_state
#print axioms bar_whirl
#print axioms charge_symm
#print axioms charge_create
#print axioms charge_remove
#print axioms charge_uu
#print axioms charge_ub
#print axioms charge_bu
#print axioms charge_bb
#print axioms charge_turning
#print axioms turning_band
#print axioms band_wide
#print axioms step_band
#print axioms takes_band
#print axioms band_apart
#print axioms sq_inner
#print axioms sum_bound
#print axioms sum_exact
end Spin
