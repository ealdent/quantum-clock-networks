import Formal.RingSixWindow
import Formal.RingSixLoop

/-!
A chart gives names to the six stations, the six sensing bits and the
three Bell bits. Each station sees precisely the indicated pair of
sensing digits and its incident Bell digits. The local port functions
include padding and any necessary change of orientation.
-/
noncomputable section
namespace RingSix
open RingObservation RingForest

abbrev Z := Fin 6
abbrev Bits := D × D × D
abbrev Word := Z → D
abbrev Link := Z × Z
abbrev Wiring := J → Link
abbrev Faces := Z → Link

def seesLink (l : Link) (i : Z) := l.1 = i ∨ l.2 = i
instance (l : Link) (i : Z) : Decidable (seesLink l i) := by unfold seesLink; infer_instance
def mask (f : Wiring) (i : Z) (x : Bits) : Bits :=
  (if seesLink (f 0) i then x.1 else 0,
    if seesLink (f 1) i then x.2.1 else 0,if seesLink (f 2) i then x.2.2 else 0)

def face (g : Faces) (w : Word) (i : Z) : H := (w (g i).1,w (g i).2)
def solid (a : D) : Word := fun _ => a
def mixed (w : Word) := ∀ a, w ≠ solid a
def nilBits : Bits := (0,0,0)

variable {E I S : Type} [Fintype E] [DecidableEq E] [Fintype S]

def spell (edge : Z ≃ E) (w : Word) := Finset.univ.filter fun i => w (edge.symm i) = 1

omit [DecidableEq E] in
theorem spell_zero (u : Z ≃ E) : spell u (solid 0) = ∅ := by simp [spell,solid]
omit [DecidableEq E] in
theorem spell_one (u : Z ≃ E) : spell u (solid 1) = Finset.univ := by simp [spell,solid]

omit [DecidableEq E] in
theorem spell_injective (u : Z ≃ E) : Function.Injective (spell u) := by
  intro w v h
  funext i
  have t := congrArg (fun s : Finset E => u i ∈ s) h
  simp only [spell,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply] at t
  rcases casesD (w i) with a|a <;> rcases casesD (v i) with b|b <;>
    rw [a,b] at t ⊢ <;> first | rfl | simp at t

omit [DecidableEq E] in
theorem spell_ordinary (u : Z ≃ E) {w : Word} (h : mixed w) : ordinary (spell u w) :=
  ⟨fun e => h 0 (spell_injective u (e.trans (spell_zero u).symm)),
    fun e => h 1 (spell_injective u (e.trans (spell_one u).symm))⟩

omit [DecidableEq E] in
theorem six_prod {k : Type} [CommMonoid k] (q : Z ≃ E) (v : E → k) :
    (∏ i, v i) = v (q 0)*v (q 1)*v (q 2)*v (q 3)*v (q 4)*v (q 5) := by
  rw [← Equiv.prod_comp q v]
  simp [Z,Fin.prod_univ_succ,mul_assoc]

omit [Fintype E] [DecidableEq E] in
theorem sum_bits {k : Type} [AddCommMonoid k] (q : Bits ≃ S) (v : S → k) :
    (∑ i, v i) = ∑ a, ∑ b, ∑ c, v (q (a,b,c)) := by
  rw [← Equiv.sum_comp q v]
  simp only [Bits,Fintype.sum_prod_type]

def CanAlign (B : Basis E S I) := ∀ (v : Local E I ℂ) (U : Report E) (d : E),
  ∃ u : Local E I ℂ, ∀ w, ray u (plain B w) = gauge U d w * ray v (plain B w)

def Fixes (B : Basis E S I) :=
  ∀ (v : Local E I ℂ) (c : ℂ), c ≠ 0 → (∀ w, ordinary w → ray v (plain B w) = c) →
    ∃ i : D, ray v (plain B (if i = 0 then ∅ else Finset.univ)) = c

theorem Fixes.one {B : Basis E S I} (f : Fixes B) (b : CanAlign B) : OneChange B := by
  intro v c h n
  obtain ⟨U,d,t⟩ := h.phase
  obtain ⟨w,s⟩ := b v U d
  obtain ⟨i,p⟩ := f w c n (fun x hx => (s x).trans (t x hx))
  rcases casesD i with rfl|rfl
  · left; simpa [s,RingForest.gauge] using p
  right; simpa [s,gauge_full] using p

structure Chart (B : Basis E S I) (g : Faces) (f : Wiring) where
  site : Z ≃ E
  edge : Z ≃ E
  aux : Bits ≃ S
  slot : Z → H → Bits → I
  parse : ∀ w y i, B (spell edge w,aux y) (site i) = slot i (face g w i) (mask f i y)

abbrev Roll (k : Type) := Z → H → Bits → k

variable {B : Basis E S I} {g : Faces} {f : Wiring}

def totalSix {k : Type} [CommSemiring k] (v : Roll k) (f : Wiring) (b : Z → H) :=
  ∑ u : D, ∑ w : D, ∑ t : D,
    v 0 (b 0) (mask f 0 (u,w,t)) * v 1 (b 1) (mask f 1 (u,w,t)) *
    v 2 (b 2) (mask f 2 (u,w,t)) * v 3 (b 3) (mask f 3 (u,w,t)) *
    v 4 (b 4) (mask f 4 (u,w,t)) * v 5 (b 5) (mask f 5 (u,w,t))

structure Shelter (g : Faces) (f : Wiring) where
  keep : Z → Bool
  key : Word
  reg : mixed key
  dry : ∀ i, keep i = true → ∀ b, mask f i b = nilBits

namespace Chart
variable (c : Chart B g f) (d : Shelter g f)

def roll {k : Type} (v : Local E I k) : Roll k :=
  fun i a y => v (c.site i) (c.slot i a y)

omit [Fintype S] in
theorem allWords (x : Finset E) : ∃ w, x = spell c.edge w := by
  refine ⟨fun i => if c.edge i ∈ x then 1 else 0,?_⟩
  ext i
  simp [spell]

def screen : Screen B where
  iso := Finset.univ.filter (fun i => d.keep (c.site.symm i))
  ref := spell c.edge d.key
  reg := spell_ordinary c.edge d.reg
  quiet := by
    intro i h x j k
    obtain ⟨i,rfl⟩ := c.site.surjective i
    obtain ⟨j,rfl⟩ := c.aux.surjective j
    obtain ⟨k,rfl⟩ := c.aux.surjective k
    obtain ⟨x,rfl⟩ := c.allWords x
    simp only [Finset.mem_filter,Equiv.symm_apply_apply] at h
    rw [c.parse,c.parse,d.dry _ h.2,d.dry _ h.2]

def freeze (w : Word) : Z → H := fun i => if d.keep i then face g d.key i else face g w i

omit [DecidableEq E] in
theorem full {k : Type} [CommSemiring k] (v : Local E I k) (w : Word) :
    ray v (plain B (spell c.edge w)) = totalSix (c.roll v) f (face g w) := by
  rw [ray,sum_bits c.aux]
  simp only [bundle,six_prod c.site,plain,c.parse,totalSix,roll]

theorem frozen {k : Type} [CommSemiring k] (v : Local E I k) (w : Word) :
    ray v ((c.screen d).swap (spell c.edge w,(c.screen d).ref)) =
      totalSix (c.roll v) f (freeze d w) := by
  have s (i a) : (c.screen d).swap (spell c.edge w,(c.screen d).ref) (c.aux a) (c.site i) =
      c.slot i (freeze d w i) (mask f i a) := by
    simp only [Screen.swap,screen,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply,
      c.parse,freeze]
    split <;> rfl
  rw [ray,sum_bits c.aux]
  simp only [bundle,six_prod c.site,s,totalSix,roll]

end Chart
end RingSix
