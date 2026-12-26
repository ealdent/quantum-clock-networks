import Formal.ClockOverlapGround

/-! An internal reading as a theorem about *all* energy minimisers.
The two hypotheses include all raw outcomes. Near the minimum we
bound the probability of the wrong sign by the energy excess. -/
noncomputable section
namespace ClockNetwork.Overlap
open Finset Resident
variable {V : Type} [Fintype V] {e : V ≃ V} {s : V → Bool} {μ κ : ℝ}

open scoped Classical in
def obstructed (s : V → Bool) := decide (loop s = -1)

theorem yes (k : loop s = -1) : obstructed s = true := by simp [obstructed,k]
theorem no (k : loop s = 1) : obstructed s = false := by
  simp [obstructed,k]
  norm_num

def floor (s : V → Bool) (μ : ℝ) := if obstructed s then μ else 0
def wrong (s : V → Bool) (f : Wave V) :=
  if obstructed s then Law.mass (minus f) else Law.mass (plus f)

theorem incorrect (s : V → Bool) (f : Wave V) : 0 ≤ wrong s f := by
  unfold wrong
  split <;> exact Law.positive_mass _

theorem tolerance (k : loop s = -1 → Gap e s κ)
    (f : Wave V) :
    floor s μ * Law.mass f + min μ (κ-μ) * wrong s f ≤ energy e s μ f := by
  rcases alternatives s with a|a
  · rw [floor,wrong,no a,if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,
      zero_mul,zero_add,budget]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Law.positive_mass _)).trans
      (le_add_of_nonneg_left (Law.positive_mass _))
  · rw [floor,wrong,yes a,if_pos rfl,if_pos rfl]
    refine le_trans ?_ (price e s (k a) μ f)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Law.positive_mass _))

theorem equal_mass (g : V → Bool) (c : ℂ) :
    Law.mass (split g c) = Law.mass (plain c : Wave V) := by
  simp only [Law.mass,same_words]

variable [Nonempty V] (h : Single e)
include h

theorem attained (s : V → Bool) (μ : ℝ) :
    ∃ f : Wave V, (∀ x, Complex.normSq (f x) = 1) ∧
      (∀ x, H e s μ f x = floor s μ * f x) ∧ energy e s μ f = floor s μ * Law.mass f := by
  rcases alternatives s with a|a
  · obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨g,⟨_,z⟩,_⟩ := (aligned h s v false).mp a
    refine ⟨split g 1,fun x => by rw [same_words]; simp [plain],?_⟩
    simp [floor,no a,energy,flat_mode z,Law.inner]
  · refine ⟨plain 1,fun _ => by simp [plain],?_⟩
    simp [floor,yes a,common_mode,earned]

/-- A variational test that neither selects a sign nor prescribes the
minimum in advance. Normalisation cancels on both sides. -/
def Minimum (e : V ≃ V) (s : V → Bool) (μ : ℝ) (f : Wave V) : Prop :=
  ∀ u, energy e s μ f * Law.mass u ≤ energy e s μ u * Law.mass f

theorem min_iff (k : loop s = -1 → Gap e s κ) (hp : 0 < μ) (small : μ < κ) (f : Wave V) :
    Minimum e s μ f ↔ energy e s μ f = floor s μ * Law.mass f := by
  have low (u) : floor s μ * Law.mass u ≤ energy e s μ u :=
    (le_add_of_nonneg_right (mul_nonneg (le_min hp.le (sub_nonneg.mpr small.le))
      (incorrect s u))).trans (tolerance k u)
  constructor
  · intro t
    obtain ⟨u,p,_,d⟩ := attained h s μ
    have m : 0 < Law.mass u := by
      rw [Law.mass]
      exact sum_pos (fun x _ => by rw [p];norm_num) univ_nonempty
    have q := t u
    rw [d,mul_right_comm] at q
    exact le_antisymm (le_of_mul_le_mul_right q m) (low f)
  · intro eq u
    rw [eq,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (low u) (Law.positive_mass _)

theorem perfect (k : loop s = -1 → Gap e s κ) (hp : 0 < μ) (small : μ < κ)
    {f : Wave V} (t : Minimum e s μ f) :
    (∀ x y, Complex.normSq (f x) = Complex.normSq (f y)) ∧
    plus f = if obstructed s then f else 0 := by
  have d := (min_iff h k hp small f).mp t
  rcases alternatives s with a|a
  · obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨g,⟨_,z⟩,_⟩ := (aligned h s v false).mp a
    rw [floor,no a,if_neg Bool.false_ne_true,zero_mul] at d
    obtain ⟨c,rfl⟩ := (flat h z hp f).mp d
    simp [no a,silent,same_words,plain]
  · rw [floor,yes a,if_pos rfl] at d
    obtain ⟨c,rfl⟩ := (twisted h a (k a) small f).mp d
    simp [yes a,loud,plain]

end ClockNetwork.Overlap
