import Formal.ClockProfileVisibility

/-!
A single copy of the shape graph hangs from every possible wall
position and color. Its only contact with other copies is the blank
vertex. The ambient space still includes all other basis words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

abbrev Basis (n q : ℕ) [NeZero n] [Fact (2 < n)] := Wall.Space n q Unit
abbrev Wave (n q : ℕ) [NeZero n] [Fact (2 < n)] := Basis n q → ℂ
abbrev Point (n q : ℕ) [NeZero n] [Fact (2 < n)] := Wall.Index n q × Shape n

def coordinate (p : Point n q) := Wall.atIndex p.1 (seated p.1.1 p.2)
def rearrange (n q : ℕ) [NeZero n] [Fact (2 < n)] :
    Point n q ≃ ZMod q × Good (rule n) where
  toFun p := (p.1.2,describe n (p.1.1,p.2))
  invFun z := (((describe n).symm z.2 |>.1,z.1),((describe n).symm z.2).2)
  left_inv := by rintro ⟨⟨x,y⟩,a⟩; simp
  right_inv := by rintro ⟨c,w⟩; simp

def pack (f : Point n q → ℂ) : Wave n q := Function.extend coordinate f (fun _ => 0)

variable (e : (n:ZMod q) ≠ 0)
include e
omit [NeZero q] in
theorem permitted (p : Point n q) : Wall.Legal (rule n) (coordinate p) :=
  (Wall.at_iff _ e _ _).mpr (fits ..)

omit [NeZero q] in
theorem injective : Function.Injective (coordinate (n:=n) (q:=q)) :=
  (Wall.place (rule n) e).injective.comp (rearrange n q).injective

omit [NeZero q] in
theorem locate {x : Basis n q} (h : Wall.Legal (rule n) x) : ∃ p, coordinate p = x := by
  obtain ⟨a,rfl⟩ := (Wall.scope _ e x).mpr h
  obtain ⟨p,rfl⟩ := (rearrange n q).surjective a
  exact ⟨p,rfl⟩

omit [NeZero q] in
theorem locate_value (f : Point n q → ℂ) (p : Point n q) : pack f (coordinate p) = f p :=
  (injective e).extend_apply _ _ _

omit [NeZero q] in
theorem outside (f : Point n q → ℂ) {x : Basis n q} (p : ¬Wall.Legal (rule n) x) :
    pack f x = 0 :=
  Function.extend_apply' _ _ _ (by rintro ⟨a,rfl⟩; exact p (permitted e a))

theorem sum_legal {Y : Type} [AddCommMonoid Y]
    (G : Basis n q → Y) (z : ∀ x, ¬Wall.Legal (rule n) x → G x = 0) :
    ∑ x, G x = ∑ i : Wall.Index n q, ∑ a : Shape n, G (coordinate (i,a)) := by
  rw [← Fintype.sum_prod_type' (fun i a => G (coordinate (i,a)))]
  symm
  exact Fintype.sum_of_injective coordinate (injective e) _ _
    (fun x h => z x (mt (locate e) h)) (fun _ => rfl)

omit [NeZero q] in
theorem moves (i j : Wall.Index n q) (a b : Shape n) :
    Wall.Bond (rule n) (coordinate (i,a)) (coordinate (j,b)) ↔
      (i = j ∧ move a b) ∨ (Wall.adjacent i j ∧ a = start n ∧ b = start n) := by
  rw [coordinate,coordinate,Wall.coordinates e]
  apply or_congr
  · exact and_congr_right fun h => by rw [← h,fixed_graph]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k,p,d⟩
    have v := (fits i.1 a).unbound (track n) p
    exact ⟨(vacant ..).mp v,(vacant ..).mp (k.symm.trans v)⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

end ClockNetwork.Resonance
