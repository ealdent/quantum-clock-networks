import Formal.ClockInterveneReservoir

/-! An intervention between the two deliveries. Copy a label without
changing the carrier. The record is inaccessible to the remainder
of the protocol. Its values need no energy splitting. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

open scoped Classical
variable {A M B D K : Type}

/-- An initially blank private record, written reversibly on the code
subspace. K can be any finite set of labels. -/
def write (f : M → K) : Send M M K :=
  fun m n k => if m = n ∧ k = f m then 1 else 0

theorem writes_energy (f : M → K) (E : M → ℝ) :
    Conserves E E (fun _ => 0) (write f) := by
  intro m n k h
  by_cases g : m = n
  · rw [g,add_zero]
  exact (h (by simp [write,g])).elim

theorem writes_once [Fintype M] [Fintype K] (f : M → K) :
    Isometry (write f) := by
  intro m n
  by_cases u : m = n <;> simp [write,ite_and,ite_mul,diagOne,eq_comm,u]

def sealed (f : M → K) (ρ : Table (A × M)) :=
  fun x y => if f x.2 = f y.2 then ρ x y else 0

theorem ignored [Fintype M] [Fintype K] (f : M → K) (ρ : Table (A × M)) :
    emit ρ (write f) = sealed f ρ := by
  funext x y
  simp only [emit,write]
  rw [sum_eq_single x.2]
  · rw [sum_eq_single y.2]
    · by_cases e : f x.2 = f y.2
      · simp [sealed,e]
      simp [sealed,e,Ne.symm e]
    · intro n _ h
      simp [h]
    · simp
  · intro m _ h
    simp [h]
  · simp

def token (E : M → ℝ) (m : M) : Set.range E := ⟨E m,m,rfl⟩

theorem energy_record [Fintype M] (E : M → ℝ) (ρ : Table (A × M)) :
    Isometry (write (token E)) ∧ Conserves E E (fun _ => 0) (write (token E)) ∧
    emit ρ (write (token E)) = sealed E ρ := by
  refine ⟨writes_once _,writes_energy _ _,?_⟩
  rw [ignored]
  funext x y
  simp only [sealed,Subtype.ext_iff,token]

def clocksOnly (H : A → ℝ) (σ : Table (A × B)) :=
  cut (fun x => H x.1) σ

theorem transfer {H : A → ℝ} {E : M → ℝ} {ρ : Table (A × M)}
    (p : Invariant (sumLaw H E) ρ) :
    sealed E ρ = clocksOnly H ρ := by
  funext x y
  by_cases e : sumLaw H E x = sumLaw H E y
  · unfold sumLaw at e
    have k : E x.2 = E y.2 ↔ H x.1 = H y.1 := by constructor <;> intro a <;> linarith
    simp only [sealed,clocksOnly,cut,k]
  simp [sealed,clocksOnly,cut,p x y e]

theorem commute_first [Fintype M] [Fintype D] (H : A → ℝ) (ρ : Table (A × M))
    (V : Send M B D) :
    emit (clocksOnly H ρ) V = clocksOnly H (emit ρ V) := by
  funext x y
  by_cases h : H x.1 = H y.1 <;> simp [clocksOnly,cut,emit,h]

theorem recorded_source [Fintype M] [Fintype D] {H : A → ℝ} {E : M → ℝ}
    {ρ : Table (A × M)} (p : Invariant (sumLaw H E) ρ) (V : Send M B D) :
    emit (sealed E ρ) V = clocksOnly H (emit ρ V) := by
  rw [transfer p,commute_first]

theorem recorded_full [Fintype M] [Fintype D] {F : Type} [Fintype F]
    {H : A → ℝ} {E : M → ℝ} {ρ : Table (A × M)}
    (p : Invariant (sumLaw H E) ρ) (τ : Table F) (V : Send (M × F) B D) :
    emit (load (sealed E ρ) τ) V = clocksOnly H (emit (load ρ τ) V) := by
  rw [transfer p,← commute_first]
  have a : load (clocksOnly H ρ) τ = clocksOnly H (load ρ τ) := by
    funext x y
    simp only [load,clocksOnly,cut,ite_mul,zero_mul]
  rw [a]

end ClockNetwork.Intervene.Carrier
