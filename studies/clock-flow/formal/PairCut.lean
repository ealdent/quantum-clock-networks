import ClockFlow.PairAll

/-! No propagation between disconnected parts, even in a product
using arbitrary coherent gates inside each part. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Finset Rungs Cells
variable {n : ℕ} {E : Links n}

def Clear (d : Fin n → Prop) (s : Word n) := ∀ i, d i → s i=false

def Separated (d : Fin n → Prop) (U : Table n) :=
  ∀ s t, U s t ≠ 0 → (Clear d s ↔ Clear d t)

theorem separate_mul {d : Fin n → Prop} {U V : Table n} (u : Separated d U)
    (v : Separated d V) : Separated d (U*V) := by
  intro s t z
  by_contra h
  apply z
  rw [mul_apply]
  apply sum_eq_zero
  intro w _
  by_cases a : U s w=0
  · rw [a,zero_mul]
  by_cases b : V w t=0
  · rw [b,mul_zero]
  exact (h ((u _ _ a).trans (v _ _ b))).elim

theorem gate_cut {i j : Fin n} {d : Fin n → Prop} (e : d i ↔ d j) (h : i≠j) (V : Qubit) :
    Separated d (gate j (readAt i) V) := by
  intro s t p
  rw [gate,block_val] at p
  split_ifs at p with a b
  · have q : t i=true := by rw [← a,away _ _ h]; exact b
    by_cases c : d i
    · exact iff_of_false (fun g => (Ne.symm Bool.false_ne_true) (b.symm.trans (g i c)))
        (fun g => (Ne.symm Bool.false_ne_true) (q.symm.trans (g i c)))
    have r (x : Fin n) (u : d x) : t x=s x := by
      have g : x≠j := by rintro rfl; exact c (e.mpr u)
      exact (congrFun a.symm x).trans (away s _ g)
    exact ⟨fun g x u => (r x u).trans (g x u),fun g x u => (r x u).symm.trans (g x u)⟩
  · have q : s j=t j := by by_contra w; simp [w] at p
    rw [← q,unchanged] at a
    rw [a]
  contradiction

theorem Joint.cut {U : Table n} (h : Joint E U) (d : Fin n → Prop)
    (c : ∀ i j, E i j → (d i ↔ d j)) : Separated d U := by
  induction h with
  | one =>
    intro s t v
    have x : s=t := by by_contra w; simp [w] at v
    rw [x]
  | controlled i j e v _ _ => exact gate_cut (c i j e) v _
  | mul _ _ a b => exact separate_mul a b
  | swap i j a =>
    have u (k : Fin n) : d k → d (Equiv.swap i j k) := by
      by_cases w : k=i
      · subst k; rw [Equiv.swap_apply_left]; exact (c _ _ a).mp
      by_cases v : k=j
      · subst k; rw [Equiv.swap_apply_right]; exact (c _ _ a).mpr
      rw [Equiv.swap_apply_of_ne_of_ne w v]; exact id
    have m (s : Word n) (r : Clear d s) : Clear d (exchange i j s) :=
      fun k v => r _ (u k v)
    intro s t z
    have g : exchange i j s=t := by by_contra w; simp [pull,w] at z
    subst t
    exact ⟨m s,fun f => by simpa only [exchange_inv i j s] using m _ f⟩

def lone (i : Fin n) (j : Fin n) := decide (j=i)

theorem missing_pair {d : Fin n → Prop} (c : ∀ i j, E i j → (d i ↔ d j))
    {i j : Fin n} (a : d i) (b : ¬d j) :
    ¬Joint E (pull (Equiv.swap (lone i) (lone j))) := by
  intro h
  have z := h.cut d c (lone i) (lone j) (by simp [pull])
  have g := z.mpr (fun k u => by
    have v : k≠j := by rintro rfl; contradiction
    simp [lone,v])
  simpa [lone] using g i a

end ClockFlow.TwoSite
