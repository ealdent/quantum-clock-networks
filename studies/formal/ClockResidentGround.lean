import Formal.ClockResidentHamiltonian

/-! Restore the raw mark coordinates. This construction works for any
record rule. Its locality is a further question, checked separately. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open Finset

variable {n : ℕ}
abbrev RecordRule (n : ℕ) := Mask n → Data n → Mask n

variable (A : RecordRule n)

/-- Change between raw mark and error coordinates. -/
def frame (z : Point n) : Point n :=
  (z.1,z.2.1,fun i => z.2.2 i ^^ A z.1 z.2.1 i)

@[simp] theorem undo (z : Point n) : frame A (frame A z) = z := by
  simp [frame]

def law (h : 2 ≤ n) : Law (Point n) (Term n) where
  cost z := penalty (frame A z)
  move p z := frame A (step p (frame A z))
  twice p z := by simp only [undo,involutive h p _]

def ray (c : ℂ) (z : Point n) : ℂ := if penalty (frame A z) = 0 then c else 0

theorem conserved (h : 2 ≤ n) (p : Term n) (z : Point n) :
    (law A h).cost ((law A h).move p z) = (law A h).cost z := by
  simp only [law,undo,preserved h]

theorem stationary (h : 2 ≤ n) (c : ℂ) : (law A h).H (ray A c) = 0 := by
  apply ((law A h).kernel _).mpr
  refine ⟨fun z hz => if_neg hz,fun p z => ?_⟩
  simp only [ray,law,undo,preserved h]

theorem ground [NeZero n] (h : 2 ≤ n) (f : Point n → ℂ) :
    (law A h).energy f = 0 ↔ ∃ c, f = ray A c := by
  rw [Law.energy_zero]
  constructor
  · rintro ⟨hs,hp⟩
    let g := fun z => f (frame A z)
    have key (p : Term n) (z : Point n) : g (step p z) = g z := by
      simpa only [law,g,undo] using hp p (frame A z)
    let r : Point n := (stripe true 0,((zeroes n,zeroes n),zeroes n,zeroes n),zeroes n)
    have hr : penalty r = 0 :=
      (minimum r).mpr ⟨(chart (true,(0 : Fin n))).property,rfl⟩
    refine ⟨g r,?_⟩
    funext z
    by_cases hz : penalty (frame A z) = 0
    · simpa only [ray,if_pos hz,g,undo] using all_minima h g key (frame A z) r hz hr
    · exact (hs z hz).trans (if_neg hz).symm
  · rintro ⟨c,rfl⟩
    exact ((law A h).kernel _).mp (stationary A h c)

/-- The equally weighted diagonal archive also commutes with H.
This linear operator has one on every admissible diagonal entry.
Divide by its trace for the mixed state. -/
def archive (f : Point n → ℂ) (z : Point n) : ℂ := ray A 1 z * f z

theorem commutes (h : 2 ≤ n) (f : Point n → ℂ) :
    (law A h).H (archive A f) = archive A ((law A h).H f) := by
  have key (p : Term n) (z : Point n) : ray A 1 ((law A h).move p z) = ray A 1 z := by
    simp only [ray,law,undo,preserved h]
  funext z
  simp only [archive, Law.H, Law.P, key, mul_add, mul_sum]
  exact congrArg₂ (· + ·) (by ring) (sum_congr rfl (fun p _ => by ring))

theorem valid [NeZero n] (a : Mask n) (u : Data n) (m : Mask n) :
    penalty (frame A (a,u,m)) = 0 ↔ Good a ∧ m = A a u := by
  rw [minimum]
  apply and_congr_right'
  change (fun i => m i ^^ A a u i) = zeroes n ↔ _
  simp only [funext_iff,zeroes]
  exact forall_congr' fun j => by cases m j <;> cases A a u j <;> decide

def row (v : Legal n × Data n) : Point n := (v.1.val,v.2,A v.1.val v.2)

theorem listed [NeZero n] (z : Point n) :
    penalty (frame A z) = 0 ↔ z ∈ Set.range (row A) := by
  obtain ⟨a,u,m⟩ := z
  rw [valid]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨(⟨a,h⟩,u),rfl⟩
  · rintro ⟨⟨b,v⟩,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := (show b.val = a ∧ v = u ∧ A b.val v = m by simpa [row] using e)
    exact ⟨b.property,rfl⟩

theorem listed_once : Function.Injective (row A) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ eq
  simp only [row,Prod.mk.injEq] at eq
  exact Prod.ext (Subtype.ext eq.1) eq.2.1

theorem average [NeZero n] (c : ℂ) (f : Point n → ℝ) :
    ∑ z, Complex.normSq (ray A c z) * f z =
    Complex.normSq c * ∑ v, f (row A v) := by
  classical
  rw [← sum_subset (subset_univ (univ.image (row A))) (by
    intro z _ he
    have hz : penalty (frame A z) ≠ 0 := fun h => he (by simpa using (listed A z).mp h)
    simp [ray,hz]),sum_image (listed_once A).injOn,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [ray, if_pos ((listed A _).mpr ⟨v,rfl⟩)]

theorem size [NeZero n] : Fintype.card (Legal n × Data n) = 2*n*2^(4*n) := by
  simp only [Data,Lamps,Fintype.card_prod,count]
  have e : Fintype.card (Mask n) = 2^n := by simp [Mask,StillGround.Cube]
  rw [e]
  rw [show 4*n = n+n+n+n by omega]
  simp only [pow_add]
  ring

theorem normal [NeZero n] (c : ℂ) :
    Law.mass (ray A c) = Complex.normSq c * (2*n*2^(4*n) : ℝ) := by
  simpa only [Law.mass,mul_one,sum_const,card_univ,nsmul_eq_mul,size,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat] using average A c (fun _ => 1)

end ClockNetwork.Resident.Ring
