import Formal.RingSixBand

/-!
Keep all row choices on the triangle. The three active stations can
be changed independently while leaving the frozen multipliers in place.
We can rotate their names without changing any physical assumption.
-/
noncomputable section
namespace RingSix

structure Tripod (E I : Type) where
  site : Z ≃ E
  left : Quad I
  middle : Quad I
  right : Quad I
  f : I
  g : I
  h : I

variable {E I L S : Type} [Fintype E] [DecidableEq E] [Fintype I] [Fintype L] [Fintype S]

def shift : Z ≃ Z where
  toFun := ![1,2,0,3,4,5]
  invFun := ![2,0,1,3,4,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def keySix {X : Type} (s : Z ≃ E) (a b c d e f : X) : E → X :=
  fun i => ![a,b,c,d,e,f] (s.symm i)

def gather (G : ArrayAt E I K) (r : Local E I K) (i : E) (m : M I) : M K :=
  fun j k => picked G r i (m j k)

namespace Tripod
variable (q : Tripod E I) (G : ArrayAt E I K) (r : Local E I K)

def a : Quad K := fun x => gather G r (q.site 0) (q.left x)
def b : Quad K := fun x => gather G r (q.site 1) (q.middle x)
def c : Quad K := fun x => gather G r (q.site 2) (q.right x)
def frozen := picked G r (q.site 3) q.f * picked G r (q.site 4) q.g * picked G r (q.site 5) q.h

def rot : Tripod E I :=
  ⟨shift.trans q.site,q.middle,q.right,q.left,q.f,q.g,q.h⟩

def load (x y z : H) := tri (q.a G r x) (q.b G r y) (q.c G r z)

end Tripod

structure ChainLimit (q : Tripod E I) (G : ArrayAt E I K) (t : L → Local E I K)
    (r : Local E I K) (e : K) : Prop where
  frame : Frame G t
  coeff : boundedRows r
  bdd : ∀ i j k, Bdd (G i j k)
  seen : ∀ i k j, G i j k ≼ₛ picked G r i k
  main : Strong (q.frozen G r)
  small : Tiny e
  nz : e ≠ 0
  live : ∀ i, Strong (q.load G r (hh i) (hh i) (hh i))
  rate : ∀ x y z, ¬equalEnds x y z → q.load G r x y z ≍ₛ e
  swap : ∀ u v w, boundedRows u → boundedRows v → boundedRows w →
    ∀ x y z, ¬equalEnds x y z → Tiny (tri (q.a G u x) (q.b G v y) (q.c G w z))
  ends : ∀ l, FinalBand (q.a G (t l)) (q.b G (t l)) (q.c G (t l)) (q.frozen G (t l))

omit [DecidableEq E] in
theorem ChainLimit.rot {q : Tripod E I} {G : ArrayAt E I K} {t : L → Local E I K}
    {r : Local E I K} {e : K} (h : ChainLimit q G t r e) :
    ChainLimit q.rot G t r e := by
  refine ⟨h.frame,h.coeff,h.bdd,h.seen,h.main,h.small,h.nz,fun i => ?_,fun x y z n => ?_,
    fun u v w bu bv bw x y z n => ?_,fun l => (h.ends l).rot⟩
  · unfold Tripod.load
    rw [← cycle]
    exact h.live i
  · unfold Tripod.load
    rw [← cycle]
    exact h.rate z x y (in_order _ _ _ (in_order _ _ _ n))
  rw [← cycle]
  exact h.swap w u v bw bu bv z x y (in_order _ _ _ (in_order _ _ _ n))

variable {B : RingObservation.Basis E S I} (c : Chart B triFaces triWire)
    {G : ArrayAt E I K} {t : L → Local E I K} {r : Local E I K} {e : K}

def Chart.tripod : Tripod E I :=
  ⟨c.site,(fun x a b => c.slot 0 x (a,b,0)),(fun y b d => c.slot 1 y (0,b,d)),
    (fun z d a => c.slot 2 z (a,0,d)),c.slot 3 (0,0) nilBits,c.slot 4 (1,1) nilBits,
    c.slot 5 (0,0) nilBits⟩

omit [Fintype E] [DecidableEq E] [Fintype I] in
theorem keySix_bdd (s : Z ≃ E) (a b c d f g : I → K) (ha : ∀ j, Bdd (a j))
    (hb : ∀ j, Bdd (b j)) (hc : ∀ j, Bdd (c j)) (hd : ∀ j, Bdd (d j))
    (hf : ∀ j, Bdd (f j)) (hg : ∀ j, Bdd (g j)) :
    boundedRows (keySix s a b c d f g) := by
  intro i j
  unfold keySix
  generalize s.symm i = j'
  fin_cases j' <;> first | exact ha j | exact hb j | exact hc j | exact hd j | exact hf j | exact hg j

theorem tri_peak (w : Window (c.screen triCover) G t r e) (i) :
    Strong (c.tripod.load G r (hh i) (hh i) (hh i)) ∧
    Strong (triP (c.roll (picked G r)) i i) ∧ Strong (triQ (c.roll (picked G r)) i i) ∧
      Strong (triR (c.roll (picked G r)) i i) := by
  let v := c.roll (picked G r)
  have b : ∀ i x y, Bdd (v i x y) := fun _ _ _ => w.probe.bounded _ _
  have d : Strong (ray (picked G r) (plain B (spell c.edge (solid i)))) := by
    rcases casesD i with rfl|rfl
    · rw [spell_zero]; exact w.low
    rw [spell_one]; exact w.high
  rw [← tri_solid,c.full,total_tri] at d
  have r' : Bdd (ringAmp v (hh i) (hh i) (hh i)) :=
    MB.tri (fun _ _ => b _ _ _) (fun _ _ => b _ _ _) (fun _ _ => b _ _ _)
  have p : Bdd (triP v i i) := b _ _ _
  have q : Bdd (triQ v i i) := b _ _ _
  have k : Bdd (triR v i i) := b _ _ _
  obtain ⟨a,h⟩ := d.of_mul r' ((p.mul q).mul k)
  obtain ⟨h,y⟩ := h.of_mul (p.mul q) k
  exact ⟨a,(h.of_mul p q).1,(h.of_mul p q).2,y⟩

theorem from_window (w : Window (c.screen triCover) G t r e) :
    ChainLimit c.tripod G t r e := by
  have b := w.probe.coeff
  have l := tri_peak c w 0
  have h := tri_peak c w 1
  have v : Strong (hold (c.roll (picked G r))) := (l.2.1.mul h.2.2.1).mul l.2.2.2
  refine ⟨w.frame,b,w.probe.Gbdd,w.probe.seen,v,w.small,w.nz,fun i => (tri_peak c w i).1,
    fun x y z n => ?_,?_,fun j => c.terminal (w.endrows j)⟩
  · have m := w.other _ (spell_ordinary c.edge (tri_mixed n))
    rw [c.frozen,hold_tri] at m
    exact m.drop v
  intro U V W u p q x y z n
  let s := c.site
  let m := keySix s (U (s 0)) (V (s 1)) (W (s 2)) (r (s 3)) (r (s 4)) (r (s 5))
  have mb : boundedRows m := keySix_bdd _ _ _ _ _ _ _ (u _) (p _) (q _) (b _) (b _) (b _)
  have k := (w.probe.swap _ mb).tiny ((w.other _ (spell_ordinary c.edge (tri_mixed n))).tiny w.small)
  rw [c.frozen,hold_tri] at k
  have eq : ∀ i j, picked G m (c.site i) j =
      picked G (![U,V,W,r,r,r] i) (c.site i) j := by
    intro i j
    unfold picked m keySix s
    rw [Equiv.symm_apply_apply]
    fin_cases i <;> rfl
  have v' : Tiny (tri (c.tripod.a G U x) (c.tripod.b G V y) (c.tripod.c G W z) *
      hold (c.roll (picked G r))) := by
    have a' : triA (c.roll (picked G m)) x = c.tripod.a G U x := by
      funext i j; exact eq 0 _
    have b' : triB (c.roll (picked G m)) y = c.tripod.b G V y := by
      funext i j; exact eq 1 _
    have c' : triC (c.roll (picked G m)) z = c.tripod.c G W z := by
      funext i j; exact eq 2 _
    simp only [ringAmp,a',b',c',Chart.roll,hold,triP,triQ,triR,eq] at k
    exact k
  simpa only [mul_inv_cancel_right₀ v.ne] using v'.mul v.inv.bdd

end RingSix
