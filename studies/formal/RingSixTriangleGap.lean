import Formal.RingSixResolution

/-!
Complete exclusion of the alternating triangle in a physical chart.
The rate argument selects the small site with the first mixed label
at all three sites. Only then do we switch the other end to its
opposite mixed label for the determinant test.
-/
noncomputable section
namespace RingSix

theorem alt_end {j : J} {i : D} (e : altLabels j = hh i) :
    j = 0 ∧ i = 0 ∨ j = 1 ∧ i = 1 := by
  rcases casesJ j with rfl|rfl|rfl <;> rcases casesD i with rfl|rfl <;>
    first | decide | exact False.elim ((by decide : ¬_) e)

def names (f : J → H) := f 0 = hh 0 ∧ f 1 = hh 1 ∧
  ∀ j i, f j = hh i → j = 0 ∧ i = 0 ∨ j = 1 ∧ i = 1

theorem label_names : names labels := ⟨rfl,rfl,fun _ _ => labels_end⟩
theorem alt_names : names altLabels := ⟨rfl,rfl,fun _ _ => alt_end⟩

theorem no_end {f : J → H} (p : names f) {i j k} (n : ¬exceptions i j k) :
    ¬equalEnds (labels i) (labels j) (f k) := by
  rintro ⟨x,a,b,c⟩
  have t := labels_end a
  have u := labels_end b
  have v := p.2.2 k x c
  apply n
  rcases casesD x with rfl|rfl <;> simp at t u v <;> rw [t,u,v] <;> unfold exceptions <;> decide

theorem outside {i j k : J} (_n : i ≠ 2) (e : j ≠ i ∨ k ≠ i) : ¬exceptions i j k := by
  rintro ⟨rfl,rfl,_⟩
  tauto

variable {E I L : Type} [Fintype E] [Fintype I] [Fintype L] {G : ArrayAt E I K}
    {q : Tripod E I} {t : L → Local E I K} {e : K} {r : Local E I K}

namespace ChainLimit
variable (h : ChainLimit q G t r e)
include h

theorem g_bdd {u : Local E I K} (s : boundedRows u) (i m) : MB (gather G u i m) :=
  fun _ _ => (s.pick h.bdd) _ _

theorem pattern {f : J → H} (n : names f) :
    Pattern e (q.a G r ∘ labels) (q.b G r ∘ labels) (q.c G r ∘ f) := by
  refine ⟨h.small,h.nz,fun _ => h.g_bdd h.coeff _ _,fun _ => h.g_bdd h.coeff _ _,
    fun _ => h.g_bdd h.coeff _ _,⟨?_,?_⟩,fun _ _ _ p => h.rate _ _ _ (no_end n p)⟩
  · simp only [Function.comp_apply,n.1]
    exact h.live 0
  simp only [Function.comp_apply,n.2.1]
  exact h.live 1

theorem fitsB {u : Local E I K} (b : boundedRows u) (j) :
    bFits (tops (q.a G r ∘ labels)) (q.third G r) j (q.second G u j) := by
  intro i k n z
  have m := h.swap _ _ _ h.coeff b h.coeff _ _ _ (no_end alt_names (outside n z))
  exact (sh_tri (h.g_bdd h.coeff (q.site 0) (q.left (labels i)))
    (h.g_bdd b (q.site 1) (q.middle (labels j)))
    (h.g_bdd h.coeff (q.site 2) (q.right (altLabels k)))).symm.trans m.sh

theorem fitsC {u : Local E I K} (b : boundedRows u) (k) :
    cFits (tops (q.a G r ∘ labels)) (q.second G r) k (q.third G u k) := by
  intro i j n z
  have m := h.swap _ _ _ h.coeff h.coeff b _ _ _ (no_end alt_names (outside n z))
  exact (sh_tri (h.g_bdd h.coeff (q.site 0) (q.left (labels i)))
    (h.g_bdd h.coeff (q.site 1) (q.middle (labels j)))
    (h.g_bdd b (q.site 2) (q.right (altLabels k)))).symm.trans m.sh

variable (m : MS (q.a G r mid) e)
include m

theorem record2 (l j i) :
    let x := e⁻¹ * response2 (q.a G (t l)) (q.b G (t l)) (q.c G (t l)) (q.frozen G (t l)) j i
    Bdd x ∧ sh x = tri (q.magnify G e (t l)) (q.second G (t l) j) (q.third G (t l) i) := by
  have a := h.frame.bounded l
  have b := h.first_bdd m a
  have c : MB (q.b G (t l) (labels j)) := h.g_bdd a (q.site 1) (q.middle (labels j))
  have d : MB (q.c G (t l) (altLabels i)) := h.g_bdd a (q.site 2) (q.right (altLabels i))
  have g := q.frozen_bdd G h.bdd a
  dsimp only [response2]
  rw [mul_left_comm,← tri_scale]
  exact ⟨g.mul (b.tri c d),by rw [sh_mul g (b.tri c d),sh_tri b c d,Tripod.magnify,tri_scale]; rfl⟩

theorem same (l j k) :
    ‖tri (q.magnify G e (t l)) (q.second G (t l) j) (q.third G (t l) k)‖ =
    ‖tri (q.magnify G e (t l)) (q.second G (t l) 2) (q.third G (t l) 2)‖ := by
  obtain ⟨a,b⟩ := h.record2 m l j k
  obtain ⟨c,d⟩ := h.record2 m l 2 2
  have z := congrArg sh (congrArg (mag e⁻¹ * ·) ((h.ends l).same j k))
  simp only [← mag_mul,sh_mag a,sh_mag c,b,d,Complex.ofReal_inj] at z
  nlinarith [norm_nonneg (tri (q.magnify G e (t l)) (q.second G (t l) j) (q.third G (t l) k)),
    norm_nonneg (tri (q.magnify G e (t l)) (q.second G (t l) 2) (q.third G (t l) 2))]

theorem determinant (l i j) (p : corners i j) :
    tri (q.magnify G e (t l)) (q.second G (t l) j) (q.third G (t l) i) *
    tri (q.magnify G e (t l)) (q.second G (t l) 2) (q.third G (t l) 2) =
    tri (q.magnify G e (t l)) (q.second G (t l) j) (q.third G (t l) 2) *
    tri (q.magnify G e (t l)) (q.second G (t l) 2) (q.third G (t l) i) := by
  have z := h.record2 m l
  rw [← (z j i).2,← (z 2 2).2,← (z j 2).2,← (z 2 i).2,← sh_mul (z j i).1 (z 2 2).1,
    ← sh_mul (z j 2).1 (z 2 i).1,mul_mul_mul_comm,mul_mul_mul_comm e⁻¹ _ e⁻¹,
    (h.ends l).minor _ _ p]

theorem reject [DecidableEq I] : False := by
  have w := h.pattern alt_names
  obtain ⟨i,j,g,b,c,d,f,u⟩ := w.cross m
  refine Resolved.impossible (P := fun l => q.magnify G e (t l)) (U := fun l => q.second G (t l))
    (V := fun l => q.third G (t l)) ?_ (w.scaled m).2 u
  exact ⟨fun l => h.fitsB (h.frame.bounded l),fun l => h.fitsC (h.frame.bounded l),
    h.fitsB h.coeff 2,h.fitsC h.coeff 2,h.same m,h.determinant m,h.resolution m⟩

omit m in
theorem impossible [DecidableEq I] : False := by
  rcases (h.pattern label_names).choose with a|b|c
  · exact h.reject a
  · exact h.rot.reject b
  exact h.rot.rot.reject c

end ChainLimit

theorem alternating_gap {S : Type} [Fintype S] [Nonempty S] [DecidableEq E] [Nonempty E]
    [Nonempty I] [DecidableEq I] {B : RingObservation.Basis E S I}
    {R : RingHaar.Ring E} (c : Chart B triFaces triWire) (b : CanAlign B) : ¬Near B R := by
  intro n
  obtain ⟨G,t,r,e,w⟩ := n.window ((tri_fixes c).one b) (c.screen triCover)
  exact (from_window c w).impossible

end RingSix
