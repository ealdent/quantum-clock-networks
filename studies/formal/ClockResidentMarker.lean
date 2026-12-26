import Formal.ClockResidentCopies

/-! The witness trade-off is attainable throughout. Encode the selected
flag with real marker amplitudes (x,y) or (y,x). The two alternatives
share every older answer. Multiply the joint vector by the common
normalizing scalar only after summing all rows. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Trace
open Finset
variable {m : ℕ} [NeZero m]

def marked (x y : ℝ) : Joint m Bool := fun r z =>
  ray plain 1 z * if indicator z = r then (x:ℂ) else y

def decode (r : Bool) (e : Edge m) (_ : Input m) := r == e.1

theorem marked_support (x y : ℝ) (r : Bool) : Supported (plain (n := 2*m)) (marked x y r) := by
  intro z h
  simp [marked,on_support plain 1 z h]

theorem label (e : Edge m) (u : Input m) (t : Bool) :
    indicator (entry e u t) = if t then e.1 else !e.1 := by
  have p : port (endAt e t).val = site e.2 := on_pair e t
  simp only [entry,indicator,row,p]
  cases t
  · simp [endAt,chart,stripe,site]
  · rw [ends]
    simp [endAt,chart,stripe,site,StillGround.flip]

theorem marked_value (x y : ℝ) (r : Bool) (e : Edge m) (u : Input m) (t : Bool) :
    amp plain (marked x y r) e u t = if t = decode r e u then (x:ℂ) else y := by
  change amp plain (ray plain 1) e u t * (if indicator (entry e u t) = r then (x:ℂ) else y) = _
  rw [constant_amp,label]
  cases t <;> cases h : e.1 <;> cases r <;> simp [decode,h]

def rows (m : ℕ) : ℝ := 4*m*Fintype.card (Input m)

theorem marker_hits (x y : ℝ) :
    hits (plain (n := 2*m)) (marked x y) decode = rows m * x^2 ∧
    misses (plain (n := 2*m)) (marked x y) decode = rows m * y^2 := by
  constructor <;> simp [misses,hits,marked_value,rows,Edge,Complex.normSq_ofReal] <;> ring

theorem marker_signal (x y : ℝ) :
    visibility (plain (n := 2*m)) (marked x y) = rows m * (2*x*y) := by
  have p (r : Bool) (e : Edge m) (u : Input m) :
      cross (amp plain (marked x y r) e u false) (amp plain (marked x y r) e u true) = 2*x*y := by
    rw [marked_value,marked_value]
    cases decode r e u <;> simp [cross] <;> ring
  have a (e : Edge m) (u : Input m) : aligned plain e u := faithful _ _ _
  simp [visibility,a,p,rows,Edge]
  ring

theorem attained (x y : ℝ) (h : x^2+y^2 = 1) :
    let F : Joint m Bool := marked x y
    mass F = rows m ∧
    2 * plusMass F - mass F = rows m * (2*q*x*y) ∧
    2 * (2 * plusMass F - mass F)^2 + (2 * hits plain F decode - mass F)^2 = (mass F)^2 := by
  intro F
  have s := statistics plain_dark (marked_support (m := m) x y)
  have e := exhaust (marked_support (m := m) x y) decode
  obtain ⟨a,b⟩ := marker_hits (m := m) x y
  rw [a,b,← mul_add,h,mul_one] at e
  rw [marker_signal] at s
  refine ⟨e.symm,by rw [s]; ring,?_⟩
  dsimp only [F]
  rw [s,← e,a,mul_pow,show q^2 = 1/2 from (sq q).trans q_sq]
  linear_combination 4 * (rows m)^2 * x^2 * h

end ClockNetwork.Resident.Ring.Trace
