import Formal.ClockInterveneRegisters
import Formal.ClockInterveneStationaryCopy

/-! Validity and statistics of the readable registers.
All command and answer bits have zero Hamiltonian. No time label
is read when the observers compare the two notebooks. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

theorem contact_trace (ρ : Table Box) (a b : Bool) :
    total (outgoing ρ a b) = total ρ := by
  rw [total]
  simp only [outgoing]
  rw [sum_comm, ← diag_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,two_contacts]
  by_cases x : i = j <;> simp [diagOne,x,Ne.symm]

theorem transfer_factor {ρ : Table Box} {D : Type} [Fintype D] {v : Box → D → ℂ}
    (h : ∀ i j, ρ i j = ∑ k, v i k * conj (v j k)) (a b : Bool) (u w : Output) :
    outgoing ρ a b u w =
      ∑ k, (∑ i, v i k * amplitude a b i u) * conj (∑ j, v j k * amplitude a b j w) := by
  simp only [outgoing,h,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm (f := fun k j => ∑ i, v i k * amplitude a b i u *
    (conj (v j k) * conj (amplitude a b j w)))]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem outgoing_state {ρ : Table Box} (s : State ρ) (a b : Bool) :
    State (outgoing ρ a b) := by
  obtain ⟨D,inst,v,h⟩ := s.gram
  exact ⟨(contact_trace ρ a b).trans s.one,D,inst,
    fun u k => ∑ i, v i k * amplitude a b i u,transfer_factor h _ _⟩

abbrev Logbook := Pair × Output

def logged (ρ : Table Box) (i j : Logbook) :=
  if i.1 = j.1 then outgoing ρ i.1.1 i.1.2 i.2 j.2 / 4 else 0

theorem log_state {ρ : Table Box} (h : State ρ) : State (logged ρ) := by
  obtain ⟨D,inst,v,k⟩ := h.gram
  let g (a : Pair) (u : Output) (y : D) := ∑ i, v i y * amplitude a.1 a.2 i u
  have rep (a : Pair) (u w : Output) :
      outgoing ρ a.1 a.2 u w = ∑ y, g a u y * conj (g a w y) := by
    exact transfer_factor k _ _ _ _
  constructor
  · rw [total,Fintype.sum_prod_type]
    have f (a : Pair) : ∑ u, logged ρ (a,u) (a,u) = 1/4 := by
      simp only [logged,if_true,div_eq_mul_inv,← sum_mul]
      change total (outgoing ρ _ _) * _ = _
      rw [contact_trace,h.one]
    norm_num [f,Pair]
  refine ⟨Pair × D,inferInstance,fun i y =>
    if i.1 = y.1 then g i.1 i.2 y.2 / 2 else 0,?_⟩
  intro i j
  rw [Fintype.sum_prod_type,logged,rep]
  rw [sum_eq_single i.1]
  · by_cases e : i.1 = j.1
    · rw [if_pos e]
      simp only [div_eq_mul_inv,sum_mul,if_true,e,map_mul,map_inv₀,map_ofNat]
      exact sum_congr rfl fun y _ => by ring
    simp [e, Ne.symm e]
  · intro a _ ne
    simp [Ne.symm ne]
  · simp

end ClockNetwork.Intervene.PairTest
