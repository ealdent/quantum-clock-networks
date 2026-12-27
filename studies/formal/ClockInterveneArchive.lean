import Formal.ClockInterveneMeter

/-! A stationary universe may contain entangled records. If the energy
is additive at readout and the records are stable under their own energy,
sorting by any such records cannot circumvent the fresh parity bound. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

variable {Y : Type} [Fintype Y]

/-- Matrix blocks in the energy basis of the rest of the apparatus.
This says [H ⊗ I + I ⊗ E, ρ] = 0. -/
def Whole (E : Y → ℝ) (ρ : Y → Y → Kernel) :=
  ∀ k l x y, comm (ρ k l) x y = ((E l:ℂ) - E k) * ρ k l x y

def totalWeight (ρ : Y → Y → Kernel) (R : Sector.Table Y) :=
  ∑ k, ∑ l, R l k * (∑ x, ρ k l x x)

def jointWeight (ρ : Y → Y → Kernel) (R : Sector.Table Y) (F : Kernel) :=
  ∑ k, ∑ l, R l k * born (ρ k l) F

/-- Factorization of one report probability only. No tensor factorization
of the state, no ground assumption and no positive branch mass needed. -/
theorem stable_record {E : Y → ℝ} {ρ : Y → Y → Kernel} {R : Sector.Table Y}
    (h : Whole E ρ) (r : Sector.Invariant E R) (i j : Bool) :
    jointWeight ρ R (accept i j) = totalWeight ρ R / 2 := by
  simp only [jointWeight,totalWeight,div_eq_mul_inv,Finset.sum_mul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases e : E l = E k
  · have z : Stationary (ρ k l) := fun x y => by rw [h,e,sub_self,zero_mul]
    rw [parity_rate,zero_strings z,mul_zero,add_zero]
    ring
  rw [r l k e,zero_mul,zero_mul,zero_mul]

/-- The four effects can even be arbitrarily correlated with the
device as long as they are stable. Acceptance uses the actual command
pair identified by the record. -/
theorem whole_chance {E : Y → ℝ} {ρ : Y → Y → Kernel}
    (h : Whole E ρ) (R : Bool → Bool → Sector.Table Y)
    (r : ∀ i j, Sector.Invariant E (R i j))
    (n : ∑ i, ∑ j, totalWeight ρ (R i j) = 1) :
    (∑ i, ∑ j, jointWeight ρ (R i j) (accept i j)) = 1/2 := by
  simp_rw [fun i j => stable_record h (r i j) i j]
  simp only [div_eq_mul_inv,← Finset.sum_mul,n]

/-- If independent choices act by energy-conserving device gates on a
common preparation, the reported state remains stationary. Here the
two permitted controls can each depend on the local bit. -/
def commanded (i j : Bool) (ρ : Kernel) :=
  let σ := if i then act false ρ else ρ
  if j then act true σ else σ

theorem choices_preserve (i j : Bool) {ρ : Kernel} (h : Stationary ρ) :
    Stationary (commanded i j ρ) := by
  cases i <;> cases j
  · exact h
  · exact acted true h
  · exact acted false h
  · exact acted true (acted false h)

theorem recorded_clock_fails :
    ¬ Sector.Invariant (fun b : Bool => if b then 1 else 0)
      (fun _ _ => 1/2) := by
  intro h
  have t := h false true (by norm_num)
  norm_num at t

end ClockNetwork.Intervene.Relay
