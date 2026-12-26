import ClockFlow.CostMode

/-! All solutions of the double commutator test. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset
variable {d N n : ℕ}

def mate (p : 0<d) (b : 2*d ∣ N) (i : Fin N) : Fin N :=
  ⟨partner d i.val, by
    unfold partner
    split_ifs with h
    · exact fits p b h i.isLt
    omega⟩

theorem involutive (p : 0<d) (b : 2*d ∣ N) (i : Fin N) :
    mate p b (mate p b i) = i := Fin.ext (reverse p i.val)

theorem mate_gap (p : 0<d) (b : 2*d ∣ N) (i : Fin N) :
    i.val+d=(mate p b i).val ∨ (mate p b i).val+d=i.val := by
  simp only [mate,partner]
  split_ifs with h
  · exact Or.inl rfl
  exact Or.inr (Nat.sub_add_cancel (le_of_not_gt fun u => h (first u)))

def switchOp (N d : ℕ) : Op N :=
  Matrix.of fun i j => if partner d i.val = j.val then 1 else 0

theorem switch_entry (p : 0<d) (b : 2*d ∣ N) (i j : Fin N) :
    switchOp N d i j = if mate p b i=j then 1 else 0 := by
  simp [switchOp,Fin.ext_iff,mate]

theorem axis_of_divides (p : 0<d) (b : 2*d ∣ N) (q : 0 < N) :
    Axis (cost N) (flat N) (switchOp N d) d := by
  refine ⟨by exact_mod_cast p,?_,(flat_test q _).mpr ?_,(gap_test _ _).mpr ?_⟩
  · apply Matrix.ext
    intro i j
    have e : mate p b j = i ↔ mate p b i = j := by
      constructor <;> rintro rfl <;> rw [involutive]
    simp only [conjTranspose_apply,switch_entry p b,e]
    split_ifs <;> simp
  · intro i
    simp [switch_entry p b]
  intro i j h
  rw [switch_entry p b] at h
  split_ifs at h with e
  · subst j
    exact_mod_cast mate_gap p b i
  contradiction

theorem classification (q : 0<N) (X : Op N) (w : ℝ) :
    Axis (cost N) (flat N) X w ↔
    ∃ d : ℕ, 0<d ∧ 2*d ∣ N ∧ w=d ∧ X = switchOp N d := by
  constructor
  · intro h
    obtain ⟨d,e,F,k⟩ := quantized q h
    refine ⟨d,F.pos,F.divides,e,Matrix.ext fun i j => ?_⟩
    change X i j = if partner d i.val = j.val then 1 else 0
    rw [← k]
    exact F.forced i j
  rintro ⟨d,p,b,rfl,rfl⟩
  exact axis_of_divides p b q

theorem binary_classification (X : Op (2^n)) (w : ℝ) :
    Axis (cost _) (flat _) X w ↔ ∃ k : Fin n, w = (2:ℝ)^k.val ∧ X = switchOp _ (2^k.val) := by
  rw [classification (by positivity)]
  constructor
  · rintro ⟨d,_,b,rfl,rfl⟩
    obtain ⟨k,q,rfl⟩ := bit_divisors.mp b
    exact ⟨⟨k,q⟩,by simp,rfl⟩
  rintro ⟨k,rfl,rfl⟩
  exact ⟨2^k.val,by positivity,bit_divisors.mpr ⟨k.val,k.isLt,rfl⟩,by simp,rfl⟩

end ClockFlow.Rungs
