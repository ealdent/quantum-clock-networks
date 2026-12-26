import Formal.ClockResidentLocalCheck

/-! Recover the tested three-word cell from the actual stationary
notebook. Fix the other flags of a legal pair and keep every hidden
assignment. Off-site marks are the same functions of those assignments
in all three rows, so they can be included in the other registers. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Cell
open Finset StillGround
variable {n : ℕ} (a : Mask n) (i : Fin n)

/-- The three words for a fixed collection of the remaining registers.
The fourth word will have zero amplitude on every such assignment. -/
def extract (f : Point n → ℂ) : Pages (Data n) where
  dark u := f (a,u,plain a u)
  off u := f (StillGround.flip i a,u,plain a u)
  lit u := f (StillGround.flip i a,u,StillGround.flip i (plain a u))

theorem mark (d : a i = false) (u : Data n) :
    plain (StillGround.flip i a) u =
      if u.1.1 i then StillGround.flip i (plain a u) else plain a u := by
  funext j
  by_cases e : j = i
  · subst j
    cases h : u.1.1 i <;> simp [plain,world,see,ink,StillGround.flip,d,h]
  · cases u.1.1 i <;> simp [plain,world,see,ink,StillGround.flip,e]

theorem absent (c : ℂ) [NeZero n] (u : Data n) :
    ray plain c (a,u,StillGround.flip i (plain a u)) = 0 := by
  apply off_mark (on_support _ _)
  intro h
  have p := congrFun h i
  simp [StillGround.flip] at p

theorem exactly [NeZero n] (d : a i = false) (c : ℂ) (u : Data n) (b m : Mask n)
    (hb : b = a ∨ b = StillGround.flip i a)
    (h : ray plain c (b,u,m) ≠ 0) :
    (b = a ∧ m = plain a u) ∨
    (b = StillGround.flip i a ∧ (m = plain a u ∨ m = StillGround.flip i (plain a u))) := by
  have t : m = plain b u := by
    by_contra e
    exact h (off_mark (on_support _ _) _ _ _ e)
  rcases hb with rfl|rfl
  · exact .inl ⟨rfl,t⟩
  · rw [mark a i d] at t
    exact .inr ⟨rfl,by split at t <;> simp [t]⟩

theorem amplitude [NeZero n] (h : Good a) (h' : Good (StillGround.flip i a))
    (d : a i = false) (c : ℂ) (u : Data n) :
    let p := extract a i (ray plain c)
    p.dark u = c ∧ p.off u = (if u.1.1 i then 0 else c) ∧
      p.lit u = (if u.1.1 i then c else 0) := by
  have e : StillGround.flip i (plain a u) ≠ plain a u := by
    intro g
    have t := congrFun g i
    simp [StillGround.flip] at t
  cases b : u.1.1 i <;> simp [extract,ray,valid,h,h',mark a i d,b,e,Ne.symm e]

theorem normalize (n : ℕ) : ∃ c : ℂ, (Fintype.card (Data n) : ℝ) * Complex.normSq c = 2 := by
  have p : (0:ℝ) < Fintype.card (Data n) := by exact_mod_cast Fintype.card_pos
  refine ⟨↑(Real.sqrt (2/Fintype.card (Data n))),?_⟩
  rw [Complex.normSq_ofReal,← sq,Real.sq_sqrt (by positivity)]
  field_simp

theorem cell [NeZero n] (h : Good a) (h' : Good (StillGround.flip i a))
    (d : a i = false) (c : ℂ) (hc : (Fintype.card (Data n) : ℝ) * Complex.normSq c = 2) :
    Ideal (extract a i (ray plain c)) := by
  intro x y z
  let p := extract a i (ray plain c)
  let w (u : Data n) := Complex.normSq (x * p.dark u + y * p.off u + z * p.lit u)
  let t : Data n ≃ Data n := ⟨other false i,other false i,pair _ _,pair _ _⟩
  have both (u : Data n) :
      w (t u) + w u = Complex.normSq c * (Complex.normSq (x+y) + Complex.normSq (x+z)) := by
    have l : (t u).1.1 i = !u.1.1 i := by simp [t,other,change,StillGround.flip]
    obtain ⟨r,s,k⟩ := amplitude a i h h' d c u
    obtain ⟨r',s',k'⟩ := amplitude a i h h' d c (t u)
    unfold w p
    rw [r,s,k,r',s',k',l]
    cases u.1.1 i <;> simp [← add_mul] <;> ring
  have g := sum_congr (s₁ := univ) rfl fun u _ => both u
  rw [sum_add_distrib,Equiv.sum_comp t w,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,hc] at g
  change ∑ u, w u = _
  linarith

end ClockNetwork.Resident.Ring.Cell
