import Formal.ClockOverlapLayer

/-! A different implementation uses only hard, undirected local
constraints. There is no energy or probability hypothesis. The
frustrated bond convention belongs to the original flag apparatus. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Finset
open Resident.Ring (Mask ahead back bad ahead_back back_ahead)
variable {n : ℕ}

def ring (n : ℕ) : Fin n ≃ Fin n := ⟨back,ahead,ahead_back,back_ahead⟩

variable [NeZero n]

theorem connected : Single (ring n) := by
  intro z k
  apply Book.same
  have t (i : Fin n) : z i = z (ahead i) := by simpa [ring] using k (ahead i)
  simpa [Book.strain,card_eq_zero,filter_eq_empty_iff] using t

/-- Both copies of every flag cancel. There is one fixed crossed
bond. Even highly excited flag words have odd defect parity. -/
theorem odd (a : Mask n) : loop (bad a) = -1 := by
  let seam (i : Fin n) := decide (i = 0)
  have eq : bad a = rename (ring n) seam a := by
    funext i
    rw [bad,rename]
    change (if i.val = 0 then _ else _) = (decide (i = 0) ^^ a i ^^ a (back i))
    have e : i.val = 0 ↔ i = 0 := by rw [Fin.ext_iff]; rfl
    simp only [e]
    by_cases t : i = 0 <;> cases a i <;> cases a (back i) <;> simp [t]
  rw [eq,unchanged,loop]
  simp [sign,seam]

def localBit (b d q : Bool) := q ^^ (d && b)

def corrected (a q : Mask n) (b : Bool) : Mask n :=
  fun i => localBit b (bad a i) (q i)

theorem check (a q : Mask n) (b : Bool) :
    loop (corrected a q b) = loop q * sign b := by
  cases b
  · simp [corrected,localBit,loop]
  · simp only [corrected,localBit,Bool.and_true,loop,sign_xor,prod_mul_distrib]
    rw [show (∏ i, sign (bad a i)) = -1 from odd a,sign_true]

theorem criterion (a q : Mask n) (b : Bool) :
    loop (corrected a q b) = 1 ↔ b = obstructed q := by
  rw [check]
  rcases alternatives q with k|k
  · cases b <;> norm_num [k,no k]
  · cases b <;> norm_num [k,yes k]

/-- A local equality of two pointer bits and one parity equation.
Only the flags at i and back i, and the source at i, are used. -/
def FitsAt (a q z r : Mask n) (i : Fin n) :=
  z (back i) = z i ∧ r (back i) = (r i ^^ localBit (z i) (bad a i) (q i))

def Allowed (a q z r : Mask n) := ∀ i, FitsAt a q z r i

theorem fixed (a q z r : Mask n) (i : Fin n) :
    Allowed a q z r ↔ z = Book.blank (z i) ∧ Fits (ring n) (corrected a q (z i)) r := by
  constructor
  · intro k
    have e : z = Book.blank (z i) := funext fun j => connected z (fun l => (k l).1) j i
    refine ⟨e, fun j => ?_⟩
    have eq : z j = z i := congrFun e j
    exact eq ▸ (k j).2
  · rintro ⟨e,t⟩ j
    have eq : z j = z i := congrFun e j
    exact ⟨(congrFun e (back j)).trans eq.symm,by rw [eq]; exact t j⟩

theorem answer {a q z r : Mask n} (k : Allowed a q z r) (i : Fin n) :
    z i = obstructed q :=
  (criterion a q _).mp (forced ((fixed _ _ _ _ i).mp k).2)

/-- Every physical flag and source word extends. The binary pin
counts solutions, and the equation holds for either value of it. -/
theorem extend (a q : Mask n) (i : Fin n) (b : Bool) :
    ∃! p : Mask n × Mask n, Allowed a q p.1 p.2 ∧ p.2 i = b := by
  obtain ⟨r,⟨pin,h⟩,only⟩ :=
    (aligned connected _ i b).mp ((criterion a q (obstructed q)).mpr rfl)
  refine ⟨(Book.blank (obstructed q),r),⟨(fixed _ _ _ _ i).mpr ⟨rfl,h⟩,pin⟩,?_⟩
  rintro ⟨z,t⟩ ⟨k,w⟩
  have ans := answer k i
  obtain ⟨p,s⟩ := (fixed _ _ _ _ i).mp k
  rw [ans] at p s
  exact Prod.ext p (only t ⟨w,s⟩)

theorem reports (h : 2 ≤ n) {a q z r : Mask n} (k : Allowed a q z r) (i : Fin n) :
    z i = false ↔ ∃ t, Section Resident.Ring.Panel.shift (Book.test q) t := by
  rw [answer k,Book.classification h]
  rcases alternatives q with t|t
  · simp [no t,t]
  · rw [yes t,t]; norm_num

end ClockNetwork.Overlap.Wire
