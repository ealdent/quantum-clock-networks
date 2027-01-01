import Duration
import Mathlib.Topology.Algebra.Order.Archimedean

/- How long there is time, from the energies. Only the differences between the energies count. If they all are whole multiples of one number, and no larger number will do, the time is Planck's constant over this number. If there is no such number, there is time of every length. -/
namespace Gaps
open Returns Chance Generate Solved Stretched HowLong Duration
open scoped InnerProductSpace Topology

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {V : ℝ → J →ₗᵢ[ℂ] J}

/-- The differences between two energies of the universe, and all that can be made from them by adding and subtracting. -/
def gaps (V : ℝ → J →ₗᵢ[ℂ] J) : AddSubgroup ℝ := AddSubgroup.closure {d | ∃ (l l' : ℝ) (a b : J), Level V l a ∧ Level V l' b ∧ a ≠ 0 ∧ b ≠ 0 ∧ d = l - l'}

theorem phase_turn (n : ℤ) : Kasner.phase (2 * Real.pi * n) = 1 := by
  unfold Kasner.phase
  rw [show -Complex.I * ((2 * Real.pi * n : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- If the universe is again what it was after the time `x`, all differences between energies have gone round a whole number of times. -/
theorem turns {x : ℝ} (h : Whole V x) {d : ℝ} (hd : d ∈ gaps V) : ∃ n : ℤ, x * d = 2 * Real.pi * n := by
  obtain ⟨z, hz⟩ := h
  refine AddSubgroup.closure_induction (p := fun d _ => ∃ n : ℤ, x * d = 2 * Real.pi * n) ?_ ⟨0, by simp⟩ (fun a b _ _ ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by push_cast; linarith⟩) (fun a _ ⟨m, hm⟩ => ⟨-m, by push_cast; linarith⟩) hd
  rintro _ ⟨l, l', a, b, ha, hb, a0, b0, rfl⟩
  obtain ⟨n, hn⟩ := phase_eq ((smul_left_injective ℂ a0 ((ha x).symm.trans (hz a))).trans (smul_left_injective ℂ b0 ((hb x).symm.trans (hz b))).symm)
  exact ⟨n, by rw [← hn]; ring⟩

/-- **When is the universe again what it was?** When all differences between energies have gone round a whole number of times. -/
theorem whole_iff (full : Dense (Submodule.span ℂ {x | Sharp V x} : Set J)) (x : ℝ) : Whole V x ↔ ∀ d ∈ gaps V, ∃ n : ℤ, x * d = 2 * Real.pi * n := by
  refine ⟨fun h d hd => turns h hd, fun h => ?_⟩
  by_contra no
  obtain ⟨l, l', a, b, ha, hb, a0, b0, ne⟩ := differ full no
  obtain ⟨n, hn⟩ := h (l - l') (AddSubgroup.subset_closure ⟨l, l', a, b, ha, hb, a0, b0, rfl⟩)
  exact ne (by rw [show x * l = x * l' + x * (l - l') by ring, Kasner.phase_add, hn, phase_turn, mul_one])

/-- One difference `d` between two energies keeps the universe from being again what it was before the time `2π / |d|`. -/
theorem not_before {d : ℝ} (hd : d ∈ gaps V) (d0 : d ≠ 0) {x : ℝ} (x0 : 0 < x) (hx : x < 2 * Real.pi / |d|) : ¬Whole V x := fun h => by
  obtain ⟨n, hn⟩ := turns h hd
  rw [lt_div_iff₀ (abs_pos.mpr d0)] at hx
  have e : x * |d| = 2 * Real.pi * |(n : ℝ)| := by
    rw [← abs_of_pos x0, ← abs_mul, hn, abs_mul, abs_of_pos Real.two_pi_pos]
  have n0 : n ≠ 0 := fun n0 => by
    rw [n0, Int.cast_zero, mul_zero] at hn
    exact (mul_ne_zero x0.ne' d0) hn
  have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
  nlinarith [Real.two_pi_pos]

variable [CompleteSpace J] {n : ℕ}

/-- **Two energies are enough for some time.** Let two states have sharp energies with the difference `d`. The bare readings of almost every question tell the time in every interval shorter than `2π / |d|`, which is Planck's constant over the difference. Nothing is assumed about the other energies. -/
theorem least (m : Motion V) (room : ∃ v : Fin (n + 2) → J, LinearIndependent ℂ v) {l l' : ℝ} {a b : J} (ha : Level V l a) (hb : Level V l' b) (a0 : a ≠ 0) (b0 : b ≠ 0) (ne : l ≠ l') :
    Sure {c : Fin (n + 1) → Dom V | Reads V (ins V) c (2 * Real.pi / |l - l'|)} :=
  (Duration.exactly m room (div_pos Real.two_pi_pos (abs_pos.mpr (sub_ne_zero.mpr ne)))).mpr fun _ x0 hx =>
    not_before (AddSubgroup.subset_closure ⟨l, l', a, b, ha, hb, a0, b0, rfl⟩) (sub_ne_zero.mpr ne) x0 hx

/-- **How long there is time, from the energies.** Let the states with sharp energies make up the universe, so that every state comes back. There are three cases.
    All energies are the same. Then nothing ever changes.
    Or all differences between energies are whole multiples of a number `g`, and `g` can be made from them by adding and subtracting. Then the bare readings of almost every question tell the time in every interval shorter than `2π / g`, and no time fits the readings of any question in an interval as long as this.
    Or there is no such number. Then the bare readings of almost every question tell the time in every interval shorter than `T`, for every length `T`. -/
theorem energies (m : Motion V) (full : Dense (Submodule.span ℂ {x | Sharp V x} : Set J)) (room : ∃ v : Fin (n + 2) → J, LinearIndependent ℂ v) :
    (∀ x, Whole V x) ∨
    (∃ g : ℝ, 0 < g ∧ gaps V = AddSubgroup.zmultiples g ∧ Sure {c : Fin (n + 1) → Dom V | Reads V (ins V) c (2 * Real.pi / g)} ∧
      ∀ (k : ℕ) (c : Fin k → Dom V) (R : Type) (t : R → ℝ) (a : ℝ), (∀ x, a ≤ x → x ≤ a + 2 * Real.pi / g → ∃ r, t r = x) → ∀ (κ : ℝ) (t' : R → ℝ), ¬Pace.Part (fun x y => ‖Untold.asked V (ins V) c (t x) - Untold.asked V (ins V) c (t y)‖) κ t') ∨
    Dense (gaps V : Set ℝ) ∧ ∀ T, 0 < T → Sure {c : Fin (n + 1) → Dom V | Reads V (ins V) c T} := by
  rcases AddSubgroup.dense_or_cyclic (gaps V) with d | ⟨g, hg⟩
  · refine Or.inr (Or.inr ⟨d, fun T T0 => (Duration.exactly m room T0).mpr fun x x0 _ h => ?_⟩)
    -- Some difference is so small that it has not gone round.
    obtain ⟨y, hy, y0, hy'⟩ := d.exists_between (show (0 : ℝ) < 2 * Real.pi / x from div_pos Real.two_pi_pos x0)
    refine not_before hy y0.ne' x0 ?_ h
    rw [abs_of_pos y0, lt_div_iff₀ y0, mul_comm]
    exact (lt_div_iff₀ x0).mp hy'
  · rcases eq_or_ne g 0 with rfl | g0
    · refine Or.inl fun x => (whole_iff full x).mpr fun d hd => ⟨0, ?_⟩
      rw [hg, AddSubgroup.closure_singleton_zero, AddSubgroup.mem_bot] at hd
      rw [hd]; simp
    · have p : 0 < |g| := abs_pos.mpr g0
      have e : gaps V = AddSubgroup.zmultiples |g| := by
        rw [hg, ← AddSubgroup.zmultiples_eq_closure]
        rcases abs_choice g with h | h <;> rw [h]
        exact AddSubgroup.zmultiples_neg.symm
      have mem : |g| ∈ gaps V := by rw [e]; exact AddSubgroup.mem_zmultiples _
      refine Or.inr (Or.inl ⟨|g|, p, e, (Duration.exactly m room (div_pos Real.two_pi_pos p)).mpr fun x x0 hx => not_before mem p.ne' x0 (by rwa [abs_abs]), fun k c R t a fill κ t' => ?_⟩)
      refine stops (Solved.world m.none m.add m.cont (ψ := 0) fun _ _ => rfl) (div_pos Real.two_pi_pos p) ((whole_iff full _).mpr fun d hd => ?_) c fill κ t'
      rw [e, AddSubgroup.mem_zmultiples_iff] at hd
      obtain ⟨k, rfl⟩ := hd
      exact ⟨k, by rw [zsmul_eq_mul]; field_simp⟩

#print axioms whole_iff
#print axioms least
#print axioms energies
end Gaps
