import ModularTime.SubsetSigns

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace


/-- In an interior degree, attaining the absolute binomial value forces
every individual sign to be the same. -/
theorem uniform_of_max (l : List Bool) (i : ℕ) (L : 0 < i) (u : i < l.length)
    (h : |coefficient l i| = (l.length.choose i : ℝ)) :
    ∃ b, ∀ a ∈ l, a = b := by
  induction l generalizing i with
  | nil => simp at u
  | cons c l ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [List.length_cons] at u
      have v := abs_add_le (coefficient l (i+1)) (sign c * coefficient l i)
      rw [← coefficient,h,List.length_cons,Nat.choose_succ_succ,Nat.cast_add,abs_mul,abs_sign,one_mul] at v
      have hu : ∃ b, ∀ a ∈ l, a = b := by
        by_cases hi : 0 < i
        · apply ih i hi (by omega)
          linarith [coefficient_bound l (i+1),coefficient_bound l i]
        by_cases ht : i+1 < l.length
        · apply ih (i+1) L ht
          linarith [coefficient_bound l (i+1),coefficient_bound l i]
        have e : l.length = 1 := by omega
        obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp e
        exact ⟨b,by simp⟩
      obtain ⟨b,hb⟩ := hu
      have eq : c = b := by
        by_contra ne
        exact (contrast hb ne i (by omega)).ne h
      exact ⟨b,fun a ha => (List.mem_cons.mp ha).elim (fun e => e.trans eq) (hb a)⟩

def agreement {J : Type*} (l s : List (J × Bool)) :=
  List.zipWith (fun x y => x.2 == y.2) l s

theorem sign_product (a b : Bool) : sign a * sign b = sign (a == b) := by
  cases a <;> cases b <;> simp [sign]

theorem agreement_length {J : Type*} {l s : List (J × Bool)} (e : l.length = s.length) :
    (agreement l s).length = l.length := by simp [agreement,e]


end ModularTime.Horizon

