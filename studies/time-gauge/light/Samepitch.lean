import Restless

/- **Waves with the same frequency.** `Standstill` needs waves whose frequencies are all different. Real light does not have this property: the two polarizations of a wave have one frequency, and so do waves in different directions. Here waves of one frequency are taken together. What counts is their common force on the matter (`force`). If hardly anything happens, then for each frequency the common force of all waves with this frequency does hardly anything to the matter (`pitch_light`), and the energy of the matter does hardly anything either (`pitch_alone`). A finite set of waves always has the property `Spaced` that is needed (`spaced_there`). -/
namespace Samepitch
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn turn_norm)
open Inlight (Evolves drive)
open Standstill

/-- The frequencies of the waves in `s` are at least `γ`, and two of them are either equal or apart by at least `γ`. -/
structure Spaced {κ : Type*} (f : κ → ℝ) (s : Finset κ) (γ : ℝ) : Prop where
  pos : 0 < γ
  high : ∀ k ∈ s, γ ≤ f k
  apart : ∀ k ∈ s, ∀ i ∈ s, f k ≠ f i → γ ≤ |f k - f i|

/-- **This is no restriction.** Every finite set of waves with positive frequencies has this property for some `γ`. -/
theorem spaced_there {κ : Type*} {f : κ → ℝ} (s : Finset κ) (pos : ∀ k ∈ s, 0 < f k) : ∃ γ, Spaced f s γ := by
  classical
  have least : ∀ (S : Finset ℝ), (∀ x ∈ S, 0 < x) → ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ S, γ ≤ x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_pos, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    | insert a S _ ih =>
      intro h
      obtain ⟨γ, γ0, le⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
      refine ⟨min a γ, lt_min (h a (Finset.mem_insert_self _ _)) γ0, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (le x hx)
  obtain ⟨γ, γ0, le⟩ := least (s.image f) fun x hx => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact pos k hk
  obtain ⟨γ', γ0', le'⟩ := least (((s ×ˢ s).filter fun p => f p.1 ≠ f p.2).image fun p => |f p.1 - f p.2|) fun x hx => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  refine ⟨min γ γ', lt_min γ0 γ0', fun k hk => (min_le_left _ _).trans (le _ (Finset.mem_image_of_mem f hk)), fun k hk i hi ne => (min_le_right _ _).trans (le' _ ?_)⟩
  exact Finset.mem_image.mpr ⟨(k, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk, hi⟩, ne⟩, rfl⟩

section groups
variable {J α : Type*} [Fintype J] {A : Finset α} {m : J → ℝ → ℂ} {y : J → α → ℝ → ℂ} {q : J → α → ℂ} {ν : α → ℝ}

/-- All terms of the speed `v` together. -/
noncomputable def group (A : Finset α) (y : J → α → ℝ → ℂ) (q : J → α → ℂ) (ν : α → ℝ) (j : J) (v t : ℝ) : ℂ := ∑ a ∈ A.filter (fun a => ν a = v), q j a * y j a t

omit [Fintype J] in
theorem regroup {M : Type*} [AddCommMonoid M] (F : α → M) : ∑ a ∈ A, F a = ∑ v ∈ A.image ν, ∑ a ∈ A.filter (fun a => ν a = v), F a :=
  (Finset.sum_fiberwise_of_maps_to (fun _ ha => Finset.mem_image_of_mem ν ha) F).symm

theorem group_change (q1 : ∀ j a, ‖q j a‖ ≤ 1) (t : ℝ) : ∑ v ∈ A.image ν, ∑ j, ‖group A y q ν j v t - group A y q ν j v 0‖ ≤ ∑ a ∈ A, ∑ j, ‖y j a t - y j a 0‖ := by
  rw [regroup (A := A) (ν := ν)]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [group, group, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (q1 j a)

theorem group_size (q1 : ∀ j a, ‖q j a‖ ≤ 1) : ∑ v ∈ A.image ν, ∑ j, ‖group A y q ν j v 0‖ ≤ ∑ a ∈ A, ∑ j, ‖y j a 0‖ := by
  rw [regroup (A := A) (ν := ν)]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (q1 j a)

/-- **What does not change is not pushed, with equal speeds.** This is `Standstill.quiet` for all terms of one speed `v₀` together. -/
theorem quiet_group {v₀ : ℝ} (h₀ : v₀ ∈ A.image ν) (moves : ∀ j t, HasDerivAt (m j) (∑ a ∈ A, q j a * turn (ν a * t) * y j a t) t) (q1 : ∀ j a, ‖q j a‖ ≤ 1) {γ : ℝ} (γ0 : 0 < γ) (gap : ∀ a ∈ A, ν a ≠ v₀ → γ ≤ |ν a - v₀|)
    {T Y : ℝ} (T0 : 0 < T) (calm : ∀ t, 0 ≤ t → t ≤ T → |v₀| * ∑ j, ‖m j t - m j 0‖ + ∑ a ∈ A, ∑ j, ‖y j a t - y j a 0‖ ≤ Y) :
    ∑ j, ‖group A y q ν j v₀ 0‖ ≤ Y + (∑ j, ‖m j T - m j 0‖ + 2 * ((∑ a ∈ A, ∑ j, ‖y j a 0‖) / γ)) / T := by
  have := quiet (Y := Y) (T := T) (A := A.image ν) (a₀ := v₀) (m := m) (y := fun j v t => group A y q ν j v t) (q := fun _ _ => 1) (ν := fun v => v) h₀ (fun j t => (moves j t).congr_deriv ?_) (fun _ _ => norm_one.le) γ0 (fun v hv ne => ?_) T0 fun t t0 tT => (add_le_add_left (group_change q1 t) _).trans (calm t t0 tT)
  · simp only [one_mul] at this
    refine this.trans (add_le_add_left (div_le_div_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left ?_ zero_le_two) _) T0.le) _)
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ γ0.le
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (group_size q1)
  · rw [regroup (A := A) (ν := ν)]
    refine Finset.sum_congr rfl fun v _ => ?_
    show _ = 1 * turn (v * t) * group A y q ν j v t
    rw [one_mul, group, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
    ring
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact gap a ha ne

end groups

section light
variable {κ : Type*} {J : Type*} [Fintype J] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {U₀ : ℝ → V ≃ₗᵢ[ℂ] V} {M : J → ℝ → V ≃ₗᵢ[ℂ] V} {x : J → V} {g : κ → V →L[ℂ] V} {f : κ → ℝ} {s : Finset κ} {w : J → κ → ℂ} {B C : V →L[ℂ] V}

/-- **The common force** of all waves of `s` with the frequency `v`. The wave `k` has the amplitude `z k`, and `g k` is what the matter does when it takes a quantum out of it. -/
noncomputable def force (g : κ → V →L[ℂ] V) (s : Finset κ) (f : κ → ℝ) (v : ℝ) (z : κ → ℂ) : V →L[ℂ] V := ∑ k ∈ s.filter (fun k => f k = v), z k • g k

theorem acts_force (v : ℝ) (z : κ → ℂ) (B : V →L[ℂ] V) : acts (force g s f v z) B = ∑ k ∈ s.filter (fun k => f k = v), z k • acts (g k) B := by
  rw [acts, force, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [acts, smul_mul_assoc, mul_smul_comm, smul_sub]

variable [CompleteSpace V]

/-- All rates of one speed together, if hardly anything happens. -/
theorem pitch_rate (h : ∀ j, Evolves U₀ (M j) (drive g (fun k => -f k) s (w j))) (w1 : ∀ j k, ‖w j k‖ ≤ 1) (one : ∑ j, ‖x j‖ ^ 2 = 1) (r : Rate U₀ B C) {v₀ : ℝ} (h₀ : v₀ ∈ (all s).image (speeds f)) {γ : ℝ} (γ0 : 0 < γ) (gap : ∀ a ∈ all s, speeds f a ≠ v₀ → γ ≤ |speeds f a - v₀|)
    {T Y : ℝ} (T0 : 0 < T) (calm : ∀ t, 0 ≤ t → t ≤ T → bustle M x g s B C |v₀| t ≤ Y) : ∑ j, ‖∑ a ∈ (all s).filter (fun a => speeds f a = v₀), shares (w j) a * mean (M j) (x j) (pushes g B C a) 0‖ ≤ Y + (2 * ‖B‖ + 2 * (load g s B C / γ)) / T := by
  have q1 : ∀ j a, ‖shares (w j) a‖ ≤ 1 := fun j a => by
    rcases a with _ | ⟨k, _ | _⟩
    · exact norm_one.le
    · rw [shares, norm_mul, Complex.norm_I, one_mul]; exact w1 j k
    · rw [shares, norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj]; exact w1 j k
  refine (quiet_group (Y := Y) (y := fun j a => mean (M j) (x j) (pushes g B C a)) (q := fun j => shares (w j)) (ν := speeds f) h₀ (fun j t => light_moves (h j) r (x j) t) q1 γ0 gap T0 fun t t0 tT => ?_).trans ?_
  · have c := calm t t0 tT
    rw [over]
    exact c
  · refine add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add (stir_le one B T) ?_) T0.le)
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_trans ?_ load_all) γ0.le) zero_le_two
    exact Finset.sum_le_sum fun a _ => means_le one _ 0

/-- **If hardly anything happens, the waves of one frequency together do hardly anything.** -/
theorem pitch_light (h : ∀ j, Evolves U₀ (M j) (drive g (fun k => -f k) s (w j))) (w1 : ∀ j k, ‖w j k‖ ≤ 1) (one : ∑ j, ‖x j‖ ^ 2 = 1) (r : Rate U₀ B C) {γ : ℝ} (sp : Spaced f s γ) {i : κ} (hi : i ∈ s)
    {T Y : ℝ} (T0 : 0 < T) (calm : ∀ t, 0 ≤ t → t ≤ T → bustle M x g s B C (f i) t ≤ Y) : ∑ j, ‖mean (M j) (x j) (acts (force g s f (f i) (w j)) B) 0‖ ≤ Y + (2 * ‖B‖ + 2 * (load g s B C / γ)) / T := by
  classical
  have fi := sp.pos.trans_le (sp.high i hi)
  have mem : ∀ {k b}, some (k, b) ∈ all s → k ∈ s := fun ha => (Finset.mem_product.mp (Finset.mem_insertNone.mp ha _ rfl)).1
  have k := pitch_rate (v₀ := -f i) h w1 one r (Finset.mem_image.mpr ⟨some (i, false), Finset.mem_insertNone.mpr fun a ha => by cases ha; exact Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩) sp.pos (fun a ha ne => ?_) T0 (Y := Y) fun t t0 tT => by rw [abs_neg, abs_of_pos fi]; exact calm t t0 tT
  · refine (Finset.sum_congr rfl fun j _ => ?_).trans_le k
    have e : ∑ a ∈ (all s).filter (fun a => speeds f a = -f i), shares (w j) a * mean (M j) (x j) (pushes g B C a) 0 = Complex.I * mean (M j) (x j) (acts (force g s f (f i) (w j)) B) 0 := by
      rw [Finset.sum_filter, over, if_neg (by rw [speeds]; linarith), zero_add, acts_force, mean_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have fk := sp.pos.trans_le (sp.high k hk)
      rw [if_neg (show ¬ speeds f (some (k, true)) = -f i by rw [speeds]; linarith), add_zero]
      by_cases c : f k = f i
      · rw [if_pos c, if_pos (by rw [speeds, c]), shares, pushes, mean_smul, mul_assoc]
      · rw [if_neg c, if_neg (by rw [speeds, neg_inj]; exact c)]
    rw [e, norm_mul, Complex.norm_I, one_mul]
  · rcases a with _ | ⟨k, _ | _⟩
    · rw [speeds, sub_neg_eq_add, zero_add, abs_of_pos fi]; exact sp.high i hi
    · rw [speeds, show -f k - -f i = f i - f k by ring]
      exact sp.apart i hi k (mem ha) fun e => ne (by rw [speeds, e])
    · have := sp.high k (mem ha)
      rw [speeds, sub_neg_eq_add, abs_of_pos (by linarith [sp.pos])]
      linarith

/-- **If hardly anything happens, the matter would not change by itself either.** -/
theorem pitch_alone (h : ∀ j, Evolves U₀ (M j) (drive g (fun k => -f k) s (w j))) (w1 : ∀ j k, ‖w j k‖ ≤ 1) (one : ∑ j, ‖x j‖ ^ 2 = 1) (r : Rate U₀ B C) {γ : ℝ} (sp : Spaced f s γ)
    {T Y : ℝ} (T0 : 0 < T) (calm : ∀ t, 0 ≤ t → t ≤ T → bustle M x g s B C 0 t ≤ Y) : ∑ j, ‖mean (M j) (x j) C 0‖ ≤ Y + (2 * ‖B‖ + 2 * (load g s B C / γ)) / T := by
  classical
  have mem : ∀ {k b}, some (k, b) ∈ all s → k ∈ s := fun ha => (Finset.mem_product.mp (Finset.mem_insertNone.mp ha _ rfl)).1
  have k := pitch_rate (v₀ := 0) h w1 one r (Finset.mem_image.mpr ⟨none, Finset.none_mem_insertNone, rfl⟩) sp.pos (fun a ha ne => ?_) T0 (Y := Y) fun t t0 tT => by rw [abs_zero]; exact calm t t0 tT
  · refine (Finset.sum_congr rfl fun j _ => ?_).trans_le k
    rw [Finset.sum_filter, over, if_pos (show speeds f none = 0 from rfl), Finset.sum_eq_zero fun k hk => ?_, add_zero, shares, pushes, one_mul]
    have fk := sp.pos.trans_le (sp.high k hk)
    rw [if_neg (by rw [speeds]; linarith), if_neg (by rw [speeds]; linarith), add_zero]
  · rcases a with _ | ⟨k, _ | _⟩
    · exact absurd rfl ne
    · rw [speeds, sub_zero, abs_neg]
      exact (sp.high k (mem ha)).trans (le_abs_self _)
    · rw [speeds, sub_zero]
      exact (sp.high k (mem ha)).trans (le_abs_self _)

end light

#print axioms spaced_there
#print axioms regroup
#print axioms group_change
#print axioms group_size
#print axioms quiet_group
#print axioms acts_force
#print axioms pitch_rate
#print axioms pitch_light
#print axioms pitch_alone
end Samepitch
