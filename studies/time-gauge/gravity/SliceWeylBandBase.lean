import SliceWeylLocal

/-! # Two spatial harmonics in a slab of arbitrarily small thickness. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Recoil
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm lineFreq)
open Scalar (omega sincTime)
open Smear (Profile)
open Slot
open Fock (Mode)
open scoped InnerProduct Real
variable {δ ε t r x y : ℝ} {p : Profile δ} {q : Profile ε} {k : Momentum}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

def line (n s : ℤ) : Momentum := fun i => if i = 0 then n else s

def signed (b : Bool) : ℤ := if b then 1 else -1

def mode (n : ℤ) (b : Bool) := line n (signed b)

def mask (k : Momentum) : Prop := (k 1 = 1 ∧ k 2 = 1) ∨ (k 1 = -1 ∧ k 2 = -1)

instance (k : Momentum) : Decidable (mask k) := by unfold mask; infer_instance

theorem mode_mask (n : ℤ) (b : Bool) : mask (mode n b) := by
  cases b <;> simp [mode,line,mask,signed]

theorem masked_iff (k : Momentum) : mask k ↔ ∃ b, k = mode (k 0) b := by
  constructor
  · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
    · refine ⟨true,?_⟩
      funext i
      fin_cases i <;> simp [mode,line,signed,h1,h2]
    · refine ⟨false,?_⟩
      funext i
      fin_cases i <;> simp [mode,line,signed,h1,h2]
  · rintro ⟨b,h⟩
    rw [h]
    exact mode_mask _ _

def place (x : ℝ) : X := fun i => if i = 0 then x else 0

def rate (n : ℤ) := lineFreq 2 n

def chargeCost (k : Momentum) : ℝ := ∑ i, |(k i:ℝ)|

theorem mode_rate (n : ℤ) (b : Bool) : omega (mode n b) = rate n := by
  cases b <;> simp [omega,rate,lineFreq,mode,line,signed,Fin.sum_univ_three]
  <;> congr 1 <;> ring

theorem rate_pos (n : ℤ) : 0 < rate n := by unfold rate lineFreq; positivity

theorem mode_cost (n : ℤ) (b : Bool) : chargeCost (mode n b) = |(n:ℝ)|+2 := by
  cases b <;> simp [chargeCost,mode,line,signed,Fin.sum_univ_three] <;> ring

theorem mode_area (p : Profile δ) (n : ℤ) (b : Bool) :
    area p (mode n b) = p.a n * p.a 1 ^ 2 := by
  cases b <;> simp [area,mode,line,signed,Fin.prod_univ_three,p.even] <;> ring

theorem mode_angle (n : ℤ) (b : Bool) (x : ℝ) :
    angle (mode n b) (place x) = n*x := by
  simp [angle,place,mode,line]
theorem rate_sq (n : ℤ) : rate n ^ 2 = 2 + (n:ℝ)^2 :=
  Real.sq_sqrt (by positivity)

theorem pair_00 (p : Profile δ) (n : ℤ) (b : Bool) :
    pair p (E 0 0) (E 0 0) (mode n b) =
      2 * p.a n * p.a 1 ^ 2 / rate n := by
  have hr := (rate_pos n).ne'
  have h : Projector.P (wave (mode n b)) 0 0 = 2 / rate n ^ 2 := by
    rw [Projector.P,← norm_sq,mode_rate]
    simp only [ADM.delta,↓reduceIte,wave,mode,line]
    field_simp
    nlinarith only [rate_sq n]
  rw [pair_EE,diagonal,h,weight,mode_area,mode_rate]
  field_simp

def inject (m : ℤ × Bool × Fin 2) : Mode := (mode m.1 m.2.1, m.2.2)

theorem inject_injective : Function.Injective inject := by
  rintro ⟨n,b,d⟩ ⟨m,c,e⟩ he
  obtain ⟨h,rfl⟩ := Prod.mk.inj he
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases b <;> cases c <;> simp [mode,line,signed] at h0 h1 ⊢ <;> exact h0

#print axioms mode_mask
#print axioms masked_iff
#print axioms mode_rate
#print axioms rate_pos
#print axioms mode_cost
#print axioms mode_area
#print axioms mode_angle
#print axioms rate_sq
#print axioms pair_00
#print axioms inject_injective

end Tidal.Recoil

end ADM.Slice
