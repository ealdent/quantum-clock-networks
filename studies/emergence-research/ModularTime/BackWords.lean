import ModularTime.BackCurve

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

abbrev Word := List ℝ
abbrev Path := List (ℝ × ℝ)
abbrev Table := Word → ℂ

def atTime (p : Path) (t : ℝ) := p.map (fun r => r.1 + t*(r.2-r.1))
def moved (w : Word) (s : ℝ) : Word := w.map (fun r => r+s)
def still (w : Word) : Path := w.map (fun r => (r,r))
def swept (w : Word) : Path := w.map (fun r => (r,r+1))
def join (b c a : List α) := b ++ c ++ a.reverse

@[simp] theorem at_len (p : Path) (t) : (atTime p t).length = p.length := List.length_map _
@[simp] theorem still_len (w : Word) : (still w).length = w.length := List.length_map _
@[simp] theorem swept_len (w : Word) : (swept w).length = w.length := List.length_map _
@[simp] theorem moved_len (w : Word) (s) : (moved w s).length = w.length := List.length_map _
@[simp] theorem join_len (b c a : List α) :
    (join b c a).length = b.length+c.length+a.length := by simp [join,Nat.add_assoc]
@[simp] theorem at_still (w : Word) (t) : atTime (still w) t = w := by simp [atTime,still,Function.comp_def]
@[simp] theorem at_swept (w : Word) (t) : atTime (swept w) t = moved w t := by
  simp [atTime,swept,moved]
@[simp] theorem moved_zero (w : Word) : moved w 0 = w := by simp [moved]
@[simp] theorem at_join (p r q : Path) (t) :
    atTime (join p r q) t = join (atTime p t) (atTime r t) (atTime q t) := by
  simp [join,atTime]
@[simp] theorem moved_join (b c a : Word) (s) :
    moved (join b c a) s = join (moved b s) (moved c s) (moved a s) := by
  simp [join,moved]
@[simp] theorem at_tail (p : Path) (t) : atTime p.tail t = (atTime p t).tail := List.map_tail
@[simp] theorem at_drop (p : Path) (t) : atTime p.dropLast t = (atTime p t).dropLast :=
  List.map_dropLast

theorem segment (x y : Word) (h : x.length = y.length) :
    ∃ p : Path, p.length=x.length ∧ atTime p 0=x ∧ atTime p 1=y := by
  refine ⟨x.zip y,by simp [h],?_,?_⟩
  · simpa [atTime] using List.map_fst_zip h.le
  · rw [atTime]
    have e : (fun r : ℝ × ℝ => r.1 + (1:ℝ)*(r.2-r.1)) = Prod.snd := by
      funext z
      ring
    rw [e,List.map_snd_zip h.ge]

theorem halves (w : Word) {k : ℕ} (lo : k+k ≤ w.length) (hi : w.length ≤ k+k+1) :
    ∃ b c a : Word, b.length=k ∧ a.length=k ∧ c.length≤1 ∧ w=join b c a := by
  let v := w.drop k
  refine ⟨w.take k,v.take (v.length-k),(v.drop (v.length-k)).reverse,?_,?_,?_,?_⟩
  · simp only [List.length_take]
    omega
  · simp only [v,List.length_reverse,List.length_drop]
    omega
  · simp only [v,List.length_take,List.length_drop]
    omega
  · rw [join,List.reverse_reverse,List.append_assoc,List.take_append_drop]
    exact (List.take_append_drop _ _).symm

theorem shift_middle (c d : Word) (h : c.length=d.length) (hc : c.length ≤ 1) :
    ∃ s, moved c s = d := by
  match c,d with
  | [],[] => exact ⟨0,rfl⟩
  | [x],[y] => exact ⟨y-x,by simp [moved]⟩
  | [],_::_ | _::_,[] | [_],_::_::_ | _::_::_,_ => simp_all <;> omega

end ModularTime.ReturnTest

