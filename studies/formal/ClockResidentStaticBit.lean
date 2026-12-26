import Formal.ClockResidentReadout

/-! Equivalently specify a stationary device in the output basis.
The product of real symmetric one-cell involutions conjugates the
energy operator. It adds no interactions between distant sites. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Axes
open Finset
variable {m : ℕ}

theorem commute_all (k : Fin m) (g : V (2*m)) (t : List (Fin m)) :
      block t (rotate (site k) g) = rotate (site k) (block t g) := by
    induction t with
    | nil => rfl
    | cons i t ih =>
      rw [block,block,ih]
      by_cases h : i = k
      · rw [h]
      · exact commute (disjoint h) _

theorem cancel (l : List (Fin m)) (f : V (2*m)) : block l (block l f) = f := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [block,block,commute_all,square,ih]

theorem change_inner (l : List (Fin m)) (f g : V (2*m)) :
    Law.inner (block l f) (block l g) = Law.inner f g := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [block,block,← symmetric,square,ih]

theorem adjoint (f g : V (2*m)) :
    Law.inner f (readAll g) = Law.inner (readAll f) g := by
  unfold readAll
  rw [← change_inner (univ : Finset (Fin m)).toList f (block _ g),cancel]

/-- An operator term commuting with rotations off its support only
has to be conjugated on the sites of that support. -/
def onSites (U : V (2*m) → V (2*m)) (s : Fin m → Bool) :=
  ∀ i, s i = false → ∀ f, U (rotate (site i) f) = rotate (site i) (U f)

theorem omit_outside (U : V (2*m) → V (2*m)) (s : Fin m → Bool)
    (h : onSites U s) (l : List (Fin m)) (f : V (2*m)) :
    block l (U (block l f)) = block (l.filter s) (U (block (l.filter s) f)) := by
  induction l generalizing f with
  | nil => rfl
  | cons k l ih =>
    have slide (g : V (2*m)) : block (k::l) g = block l (rotate (site k) g) := by
      rw [block,commute_all]
    cases e : s k
    · rw [List.filter_cons_of_neg (by simp [e]),slide,block,h k e,square,ih]
    · simp only [List.filter_cons,e,if_true,block]
      rw [← commute_all k f l,ih,commute_all k f]

variable (A : RecordRule (2*m)) (h : 2 ≤ 2*m)

def outputH (f : V (2*m)) := readAll ((law A h).H (readAll f))

theorem hermitian (f g : V (2*m)) :
    Law.inner f (outputH A h g) = Law.inner (outputH A h f) g := by
  rw [outputH,outputH,adjoint,Law.hermitian,adjoint]

theorem lowest (f : V (2*m)) :
    0 ≤ (Law.inner f (outputH A h f)).re := by
  rw [outputH,adjoint]
  exact (law A h).positive _

theorem static_ground [NeZero m] (f : V (2*m)) :
    (Law.inner f (outputH A h f)).re = 0 ↔ ∃ c, f = readAll (ray A c) := by
  rw [outputH,adjoint]
  change (law A h).energy (readAll f) = 0 ↔ _
  rw [ground]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,by rw [← hc]; unfold readAll; rw [cancel]⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,cancel _ _⟩

theorem stationary_bit (c : ℂ) : outputH A h (readAll (ray A c)) = 0 := by
  unfold outputH readAll
  rw [cancel,stationary]
  have z (l : List (Fin m)) : block l 0 = 0 := by
    rw [← Law.zero_mass,norm_block,Law.zero_mass]
  exact z _

end ClockNetwork.Resident.Ring.Axes
