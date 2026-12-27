import Formal.ClockInterveneInspect

/-! A fixed, energy-conserving machine with a fresh input port.
A supplied pair goes through unchanged. With the port empty, the same
machine prepares a pair from memory. The mode is part of the source
preparation, independent of all observer choices. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

open scoped Classical
variable {A M B D : Type}

def freshEnergy (L : B → ℝ) : Option B → ℝ
  | none => 0
  | some b => L b

def outEnergy (G : D → ℝ) (E : M → ℝ) : D ⊕ M → ℝ
  | .inl r => G r
  | .inr m => E m

def device (V : Send M B D) : Send (M × Option B) B (D ⊕ M)
  | (m,none),b,.inl r => V m b r
  | (m,some x),b,.inr n => if x = b ∧ m = n then 1 else 0
  | _,_,_ => 0

theorem device_energy {V : Send M B D} {E : M → ℝ} {L : B → ℝ} {G : D → ℝ}
    (k : Conserves E L G V) :
    Conserves (sumLaw E (freshEnergy L)) L (outEnergy G E) (device V) := by
  rintro ⟨m,_|x⟩ b (r|n) h <;> simp [device,sumLaw,freshEnergy,outEnergy] at h ⊢
  · exact k m b r h
  obtain ⟨rfl,rfl⟩ := h
  ring

variable [Fintype M] [Fintype B] [Fintype D]

theorem device_iso {V : Send M B D} (k : Isometry V) : Isometry (device V) := by
  rintro ⟨m,_|x⟩ ⟨n,_|y⟩ <;> simp only [Fintype.sum_sum_type,device]
  · simpa [diagOne] using k m n
  · simp [diagOne]
  · simp [diagOne]
  by_cases a : m = n <;> by_cases b : x = y <;>
    simp [ite_and,ite_mul,diagOne,a,b,eq_comm]

def emptyPort (B : Type) : Table (Option B) := blade none none

def payload (p : Table B) : Table (Option B)
  | some x,some y => p x y
  | _,_ => 0

theorem empty_valid : State (emptyPort B) := by
  refine ⟨?_,Unit,inferInstance,fun x _ => diagOne x none,?_⟩
  · simp [total,emptyPort,blade]
  intro i j
  cases i <;> cases j <;> simp [emptyPort,blade,diagOne]

theorem empty_fixed (L : B → ℝ) : Invariant (freshEnergy L) (emptyPort B) :=
  ((populations (freshEnergy L)).1 none).2

theorem payload_valid {σ : Table B} (s : State σ) : State (payload σ) := by
  obtain ⟨C,f,w,g⟩ := s.gram
  refine ⟨?_,C,inferInstance,fun x c => Option.elim x 0 (fun i => w i c),?_⟩
  · simpa [total,Fintype.sum_option,payload] using s.one
  intro i j
  cases i <;> cases j <;> simp [payload,g]

theorem from_memory (ρ : Table (A × M)) (V : Send M B D) :
    emit (load ρ (emptyPort B)) (device V) = emit ρ V := by
  funext x y
  simp [emit,load,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_sum_type,
    device,emptyPort,blade]

theorem from_port (ρ : Table (A × M)) (τ : Table B) (V : Send M B D) :
    emit (load ρ (payload τ)) (device V) = tensor (left ρ) τ := by
  funext x y
  simp only [emit,load,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_sum_type,
    device,payload,map_zero,mul_zero,zero_mul,sum_const_zero,zero_add,add_zero]
  simp only [tensor,withProgram,left,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single x.2]
  · rw [sum_eq_single m]
    · rw [sum_eq_single y.2]
      · simp
      · intro j _ e
        simp [e]
      · simp
    · intro n _ h
      simp [ite_and,h]
    · simp
  · intro i _ h
    simp [h]
  · simp

end ClockNetwork.Intervene.Carrier
