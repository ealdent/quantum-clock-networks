import Formal.ClockResidentEnergy

/-! Two anonymous local possibilities. The overlap is equality of the
one bit visible on both sides of a contact. The two alternatives have
no common names across contacts. -/
noncomputable section
namespace ClockNetwork.Overlap
open Finset
variable {V : Type}

/-- Two observed bits satisfy one local parity check. -/
def allowed (s : Bool) (x : Bool × Bool) := (x.1 ^^ x.2) = s

def port (s b : Bool) := (b,b ^^ s)

theorem possibilities (s : Bool) (x : Bool × Bool) :
    allowed s x ↔ x = port s x.1 := by
  obtain ⟨a,b⟩ := x
  cases s <;> cases a <;> cases b <;> simp [allowed,port]

theorem anonymous (s : Bool) :
    port s true ≠ port s false ∧
    ∀ x, allowed s x ↔ x = port s false ∨ x = port s true := by
  unfold allowed port
  cases s <;> decide

def shares (x y : Bool × Bool) := x.2 = y.1

theorem partner (s t : Bool) (x : Bool × Bool) :
    (∃! y, allowed t y ∧ shares x y) ∧ (∃! y, allowed s y ∧ shares y x) := by
  constructor
  · refine ⟨port t x.2,⟨(possibilities _ _).mpr rfl,rfl⟩,?_⟩
    rintro y ⟨h,e⟩
    exact ((possibilities _ _).mp h).trans (congrArg (port t) (Eq.symm e))
  · refine ⟨port s (x.1 ^^ s),⟨(possibilities _ _).mpr rfl,?_⟩,?_⟩
    · simp [shares,port]
    rintro y ⟨h,e⟩
    obtain ⟨a,b⟩ := y
    change b = x.1 at e
    change (a ^^ b) = s at h
    rw [← e,← h]
    cases a <;> cases b <;> rfl

/-- A spatial convention for listing undirected edges once. -/
def Single (e : V ≃ V) : Prop :=
  ∀ f : V → Bool, (∀ v, f (e v) = f v) → ∀ v w, f v = f w

theorem Single.constant {e : V ≃ V} (h : Single e) {X : Type*} (f : V → X)
    (k : ∀ v, f (e v) = f v) (a b : V) : f a = f b := by
  classical
  have t := h (fun v => decide (f a = f v)) (by intro v; simp only [k]) a b
  simpa using t.symm

variable (e : V ≃ V) (s : V → Bool)

/-- One local alternative per vertex, consistent on every overlap.
This is the existence question, not an axiom of the device. -/
def Section (r : V → Bool × Bool) : Prop :=
  (∀ v, allowed (s v) (r v)) ∧ ∀ v, shares (r v) (r (e v))

def Fits (g : V → Bool) := ∀ v, g (e v) = (g v ^^ s v)

theorem decode (r : V → Bool × Bool) :
    Section e s r ↔ (∀ v, r v = port (s v) (r v).1) ∧ Fits e s (fun v => (r v).1) := by
  simp_rw [Section,possibilities]
  refine and_congr_right fun h => ?_
  unfold shares Fits
  have hr (v : V) : (r v).2 = ((r v).1 ^^ s v) := congrArg Prod.snd (h v)
  simp_rw [hr,eq_comm]

theorem encode (g : V → Bool) :
    Section e s (fun v => port (s v) (g v)) ↔ Fits e s g := by
  simp [decode,port]

def mate (x : V × Bool) := (e x.1,x.2 ^^ s x.1)

theorem edge (v : V) (b c : Bool) :
    shares (port (s v) b) (port (s (e v)) c) ↔ mate e s (v,b) = (e v,c) := by
  simp [shares,port,mate]

def join : V × Bool ≃ V × Bool where
  toFun := mate e s
  invFun y := (e.symm y.1,y.2 ^^ s (e.symm y.1))
  left_inv x := by simp [mate]
  right_inv y := by simp [mate]

def exchange : V × Bool ≃ V × Bool where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem commute (x : V × Bool) : join e s (exchange x) = exchange (join e s x) := by
  obtain ⟨v,b⟩ := x
  simp only [join,mate,exchange,Equiv.coe_fn_mk]
  cases b <;> cases s v <;> rfl

end ClockNetwork.Overlap
