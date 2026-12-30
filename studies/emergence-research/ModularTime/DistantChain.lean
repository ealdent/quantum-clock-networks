import ModularTime.DistantPhase

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Probing
open Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two arithmetic progressions, with labels in units of 1/n.
The lower row joins 1 to 2, the other joins 4 to D. -/
def label (n D : ℕ) (b : Bool) (i : ℕ) :=
  if b then 4*n+(D-4)*i else n+i

def energy (n D : ℕ) (b : Bool) (i : ℕ) : ℝ := (label n D b i : ℝ)/n

def slot (n D m : ℕ) (b : Bool) (i : ℕ) : ℕ := 1+m*label n D b i
def mesh (n m : ℕ) : ℝ := 1/((m:ℝ)*n)

variable {n D m : ℕ}

theorem endpoints (hn : 0 < n) (hd : 4 < D) :
    energy n D false 0 = 1 ∧ energy n D false n = 2 ∧
    energy n D true 0 = 4 ∧ energy n D true n = D := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [energy,label,Bool.false_eq_true,↓reduceIte,add_zero,mul_zero,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 4 ≤ D by omega)]
  constructor
  · field_simp
  constructor
  · field_simp;ring
  constructor
  · field_simp
  · field_simp;ring

theorem slots_unique (hn : 0 < n) (hd : 4 < D) (hm : 0 < m) :
    Function.Injective (fun i : Bool × Fin (n+1) => slot n D m i.1 i.2.val) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have e : label n D b i = label n D c j :=
    Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
  cases b <;> cases c <;> simp [label] at e ⊢
  · exact Fin.ext e
  · omega
  · omega
  · exact Fin.ext (by omega)

theorem slot_energy (hn : 0 < n) (hm : 0 < m) (D : ℕ) (b : Bool) (i : ℕ) :
    slot n D m b i * mesh n m = energy n D b i + mesh n m := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have q : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold slot energy mesh
  push_cast
  field_simp
  ring

theorem adjacent {x y l : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (h : y-x ≤ l) :
    |rate y - rate x| ≤ l := by
  have s : 0 < 2+x := by linarith
  have t : 0 < 2+y := by linarith
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (show rate y ≤ rate x by exact one_div_le_one_div_of_le s (by linarith)))]
  apply le_trans _ h
  unfold rate
  have p : 1 ≤ (2+x)*(2+y) := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right p (sub_nonneg.mpr hy)]

theorem step (hn : 0 < n) (hd : 4 < D) (b : Bool) (i : ℕ) :
    |rate (energy n D b (i+1))-rate (energy n D b i)| ≤ (D:ℝ)/n := by
  have h : (4:ℝ) < D := by exact_mod_cast hd
  have l : 0 < (n:ℝ) := by exact_mod_cast hn
  refine adjacent (by unfold energy;positivity) ?_ ?_
  · apply div_le_div_of_nonneg_right _ l.le
    exact_mod_cast (show label n D b i ≤ label n D b (i+1) by
      cases b <;> simp [label,Nat.mul_succ])
  · rw [energy,energy,← sub_div]
    apply div_le_div_of_nonneg_right _ l.le
    cases b <;> simp only [label,Bool.false_eq_true,↓reduceIte,
      Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 4 ≤ D by omega),
      Nat.cast_one,Nat.cast_ofNat] <;> linarith

end ModularTime.Comparison.Probing
end
