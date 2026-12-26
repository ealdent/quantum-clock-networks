import Formal.ClockInterveneFrontierTie

/-! With at least two levels at each device, matching the ladder at any positive unsaturated budget characterizes the spectra up to the two offsets and a common scale. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable {a b : ℕ} {h : Fin a → ℝ} {k : Fin b → ℝ} {α : ℝ}

def equallySpaced (h : Fin a → ℝ) (k : Fin b → ℝ) :=
  ∃ c u v : ℝ, 0 < c ∧ (∀ i, h i = u + (i.val:ℝ)*c) ∧
    ∀ j, k j = v + (j.val:ℝ)*c

theorem arithmetic (h : Fin a → ℝ) (c : ℝ) (o : Fin a) (e : o.val = 0)
    (f : ∀ i j : Fin a, i.val+1 = j.val → h j - h i = c) :
    ∀ i, h i = h o + (i.val:ℝ)*c := by
  cases a
  · exact Fin.elim0 o
  intro i
  induction i using Fin.inductionOn
  · rw [show o = 0 from Fin.ext e]
    simp
  rename_i i ih
  have g := f i.castSucc i.succ rfl
  rw [ih] at g
  simp only [Fin.val_succ,show i.castSucc.val = i.val from rfl,Nat.cast_add,Nat.cast_one] at *
  linarith

theorem rigidity (p : StrictMono h) (q : StrictMono k)
    (A : 2 ≤ a) (B : 2 ≤ b) (z : (spectrum (sumLaw h k)).card ≤ a+b-1) :
    equallySpaced h k := by
  let i : Fin a := ⟨0,by omega⟩
  let j : Fin a := ⟨1,by omega⟩
  let u : Fin b := ⟨0,by omega⟩
  let v : Fin b := ⟨1,by omega⟩
  have r (x y : Fin a) (s t : Fin b) (m : x.val+1 = y.val) (n : s.val+1 = t.val) :
      h y - h x = k t - k s := by
    have e : sumLaw h k (y,s) = sumLaw h k (x,t) := by
      apply same_rank
      rw [ranked p q z,ranked p q z]
      omega
    simp only [sumLaw] at e
    linarith
  refine ⟨k v - k u,h i,k u,sub_pos.mpr (q (show u < v from Nat.zero_lt_one)),
    arithmetic h _ i rfl (fun x y t => r x y u v t rfl),
    arithmetic k _ u rfl ?_⟩
  exact fun x y t => (r i j x y rfl t).symm.trans (r i j u v rfl rfl)

theorem same_curve (u : equallySpaced h k) (α : ℝ) :
    curve (sumLaw h k) α = curve (ladder a b) α := by
  obtain ⟨c,l,r,p,v,w⟩ := u
  have e (x : Cell a b) : sumLaw h k x = (l+r) + ladder a b x*c := by
    simp only [sumLaw,ladder,v,w,step]
    ring
  have t (x : Cell a b) :
      band (sumLaw h k) (sumLaw h k x) = band (ladder a b) (ladder a b x) := by
    ext y
    rw [mem,mem,e,e,add_right_inj,mul_left_inj' p.ne']
  rw [volume,volume]
  exact congrArg _ (sum_congr rfl fun x _ => by rw [credit,credit,count,count,t])

theorem unique_steps (p : StrictMono h) (q : StrictMono k)
    (A : 2 ≤ a) (B : 2 ≤ b) (u : 0 < α) (v : (min a b:ℕ)*α ≤ 1) :
    curve (sumLaw h k) α = curve (ladder a b) α ↔ equallySpaced h k :=
  ⟨fun w => rigidity p q A B (few_sums p q u v w),fun w => same_curve w α⟩
end Frontier

end ClockNetwork.Intervene.Visibility
