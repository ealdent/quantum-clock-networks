import Formal.ClockInterveneBinary

/-! A source hands out A. Only M connects it to the later preparation
of B. An arbitrary finite channel can use M and new resources, but has
no access to A again. For the lower bound even the channel's energy
restriction and trace preservation can be dropped. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

variable {A B M D : Type}
abbrev Send (M B D : Type) := M → B → D → ℂ

def Isometry [Fintype B] [Fintype D] (V : Send M B D) :=
  ∀ i j, (∑ b, ∑ k, V i b k * conj (V j b k)) = diagOne i j

def Conserves (E : M → ℝ) (L : B → ℝ) (G : D → ℝ) (V : Send M B D) :=
  ∀ i b k, V i b k ≠ 0 → E i = L b + G k

variable [Fintype M] [Fintype D]

def emit (ρ : Table (A × M)) (V : Send M B D) : Table (A × B) :=
  fun x y => ∑ i, ∑ j, ρ (x.1,i) (y.1,j) * ∑ k, V i x.2 k * conj (V j y.2 k)

theorem preserves_positive {ρ : Table (A × M)} (h : Positive ρ) (V : Send M B D) :
    Positive (emit ρ V) := by
  obtain ⟨C,inst,w,g⟩ := h
  refine ⟨C × D,inferInstance,fun x t => ∑ i, w (x.1,i) t.1 * V i x.2 t.2,?_⟩
  intro x y
  rw [emit,Fintype.sum_prod_type]
  simp only [g,map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  conv_rhs =>
    enter [2,c]
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem emit_total [Fintype A] [Fintype B] (ρ : Table (A × M))
    {V : Send M B D} (h : Isometry V) : total (emit ρ V) = total ρ := by
  classical
  simp only [total,emit,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum,h i]
  rw [sum_eq_single i]
  · simp [diagOne]
  · intro b _ hb
    simp [diagOne,Ne.symm hb]
  · simp

theorem emit_state [Fintype A] [Fintype B] {ρ : Table (A × M)}
    (s : State ρ) {V : Send M B D} (h : Isometry V) : State (emit ρ V) :=
  ⟨(emit_total ρ h).trans s.one,preserves_positive s.gram _⟩

theorem emit_cut (H : A → ℝ) (ρ : Table (A × M)) {V : Send M B D} {E L G}
    (h : Conserves E L G V) :
    emit (cut (sumLaw H E) ρ) V = cut (sumLaw H L) (emit ρ V) := by
  funext x y
  simp only [emit,cut,mul_sum,ite_mul,zero_mul]
  by_cases eq : sumLaw H L x = sumLaw H L y
  · rw [if_pos eq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    · rfl
    rename_i e
    rw [sum_const_zero]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases a : V i x.2 k = 0
    · simp [a]
    by_cases b : V j y.2 k = 0
    · simp [b]
    exact (e (by simp [sumLaw,h _ _ _ a,h _ _ _ b,← add_assoc,show H x.1 + L x.2 = _ from eq])).elim
  rw [if_neg eq]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split
  · rename_i e
    refine sum_eq_zero fun k _ => ?_
    by_cases a : V i x.2 k = 0
    · simp [a]
    by_cases b : V j y.2 k = 0
    · simp [b]
    simp only [sumLaw,h _ _ _ a,h _ _ _ b,← add_assoc,add_left_inj] at e
    exact (eq e).elim
  · simp

end ClockNetwork.Intervene.Carrier
