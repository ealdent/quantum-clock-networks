import Formal.ClockResidentAgreement

/-! An exhaustive, disjoint matching of the legal masks of an even ring.
Each even cell can select itself using only the two adjacent odd flags.
The two arms of an edge are named only for counting the matrix elements. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset
variable {m : ℕ}

abbrev Edge (m : ℕ) := Bool × Fin m

def place (k : Fin m) (t : Bool) : Fin (2*m) :=
  ⟨2*k.val + t.toNat,by
    cases t <;> simp
    omega⟩

def site (k : Fin m) : Fin (2*m) := place k false

theorem unique_place (k l : Fin m) (t u : Bool) :
    place k t = place l u ↔ k = l ∧ t = u := by
  cases t <;> cases u <;> simp [place,Fin.ext_iff] <;> omega

theorem placed (i : Fin (2*m)) : ∃ k t, place k t = i := by
  refine ⟨⟨i.val / 2,by omega⟩,decide (i.val%2 = 1),?_⟩
  by_cases h : i.val%2 = 1 <;> simp [place,h,Fin.ext_iff] <;> omega

def endAt (e : Edge m) (t : Bool) := chart (e.1,place e.2 t)

def matchAll [NeZero (2*m)] : (Edge m × Bool) ≃ Legal (2*m) :=
  Equiv.ofBijective (fun q => endAt q.1 q.2) (by
    constructor
    · rintro ⟨⟨b,k⟩,t⟩ ⟨⟨c,l⟩,u⟩ g
      obtain ⟨rfl,eq⟩ := unique_coords b c (place k t) (place l u) (congrArg Subtype.val g)
      obtain ⟨rfl,rfl⟩ := (unique_place _ _ _ _).mp eq
      rfl
    · intro a
      obtain ⟨⟨b,i⟩,rfl⟩ := coords.surjective a
      obtain ⟨k,t,rfl⟩ := placed i
      exact ⟨((b,k),t),rfl⟩)

theorem next_place (k : Fin m) : ahead (site k) = place k true := by
  simp [ahead,site,place,Fin.ext_iff]
  omega

theorem ends (e : Edge m) :
    (endAt e true).val = StillGround.flip (site e.2) (endAt e false).val :=
  (flip_stripe e.1 (site e.2)).symm

theorem enabled (e : Edge m) (t : Bool) (l : Fin m) :
    gate (endAt e t).val (site l) = true ↔ l = e.2 := by
  have h : 2 ≤ 2*m := by have := l.isLt; omega
  have f : faults (endAt e t).val = {place e.2 t} := sole _ _
  rw [gate_iff h f,eq_comm (a := site l) (b := back _),before_iff,next_place,site,
      unique_place,unique_place]
  cases t <;> simp [eq_comm]

theorem exactly_one [NeZero (2*m)] (v : Legal (2*m)) :
    ∃! k : Fin m, gate v.val (site k) = true := by
  obtain ⟨⟨e,t⟩,rfl⟩ := matchAll.surjective v
  exact ⟨e.2,(enabled e t e.2).mpr rfl,fun k hk => (enabled e t k).mp hk⟩

theorem idle_odd (j k : Fin m) : site j ≠ place k true := by
  simp [site,unique_place]

theorem only_odd (k l : Fin m) : back (site k) ≠ site l ∧ ahead (site k) ≠ site l := by
  rw [Ne,Ne,before_iff,next_place,next_place]
  exact ⟨idle_odd _ _, Ne.symm (idle_odd _ _)⟩

theorem empty_pair [NeZero m] (e : Edge m) :
    EmptySide e.1 (site e.2) ↔ e = (true,0) := by
  obtain ⟨b,k⟩ := e
  cases b <;> simp [EmptySide,site,place,← Fin.val_eq_zero_iff]
  omega

theorem totals [NeZero m] :
    (∑ e : Edge m, overlap plain e.1 (site e.2)) = (2*m:ℝ) * Fintype.card (Data (2*m)) ∧
    2 * (∑ e : Edge m, overlap rival e.1 (site e.2)) =
      (2*m+1 : ℝ) * Fintype.card (Data (2*m)) := by
  constructor
  · simp [fixed_overlap,Edge]
  · have E (e : Edge m) : (if EmptySide e.1 (site e.2) then (2:ℝ) else 1) =
        1 + if e = (true,0) then 1 else 0 := by
      simp only [empty_pair]
      split <;> norm_num
    rw [mul_sum]
    simp_rw [wired_overlap,E]
    rw [← sum_mul,sum_add_distrib]
    simp [Edge]

end ClockNetwork.Resident.Ring
