import Formal.RingSixProbes

/-!
Measure a product of three arbitrary local forms and the three frozen
satellite entries. The squared mass factors in the two variable labels.
The same identity detects every product nonzero on the generic probes.
-/
noncomputable section
namespace RingSix

variable {E I L : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype L]
    {G : ArrayAt E I K} {r : Local E I K} {q : Tripod E I}
    {t : L → Local E I K} {e : K}

namespace Tripod
variable (q : Tripod E I) (G : ArrayAt E I K) (e : K)

def first (u : Local E I K) := sm (e⁻¹ • q.a G u mid)
def magnify (u : Local E I K) := sh (q.frozen G u) • q.first G e u
def second (u : Local E I K) := tops (q.b G u ∘ labels)
def third (u : Local E I K) := tops (q.c G u ∘ altLabels)
def panel (A B C : I → K) : Local E I K :=
  keySix q.site A B C (col (G (q.site 3)) q.f) (col (G (q.site 4)) q.g) (col (G (q.site 5)) q.h)

omit [DecidableEq E] [DecidableEq I] in
theorem read_panel (A B C : I → K) (u : Local E I K) :
    evals (q.panel G A B C) u =
      q.frozen G u * read (u (q.site 0)) A * read (u (q.site 1)) B * read (u (q.site 2)) C := by
  rw [evals,six_prod q.site]
  simp [panel,keySix,frozen,picked,read,col]
  ring

omit [DecidableEq E] [Fintype E] in
theorem panel_support (g : ∀ i j k, Bdd (G i j k)) {A B C : I → K}
    (s : supportedAt (G (q.site 0)) A) (u : supportedAt (G (q.site 1)) B)
    (v : supportedAt (G (q.site 2)) C) : supportedBy G (q.panel G A B C) := by
  have p (i x) : supportedAt (G (q.site i)) (col (G (q.site i)) x) :=
    ⟨fun _ => g _ _ _,col_test _ _⟩
  intro i
  obtain ⟨i,rfl⟩ := q.site.surjective i
  simp only [panel,keySix,Equiv.symm_apply_apply]
  fin_cases i
  · exact s
  · exact u
  · exact v
  · exact p 3 _
  · exact p 4 _
  exact p 5 _

omit [DecidableEq E] [Fintype E] [DecidableEq I] in
theorem frozen_bdd {u : Local E I K} (g : ∀ i j k, Bdd (G i j k)) (b : boundedRows u) :
    Bdd (q.frozen G u) :=
  (((b.pick g) _ _).mul ((b.pick g) _ _)).mul ((b.pick g) _ _)

end Tripod

omit [DecidableEq E] [DecidableEq I] in
theorem score_live {x : Local E I K} (s : supportedBy G x) (b : boundedRows r)
    (p : sh (evals x r) ≠ 0) : ∏ i, scoreAt (x i) ≠ 0 := by
  have f (i) := read_bdd (s i).1 (b i)
  rw [evals,(sh_prod (f := fun i => read (r i) (x i)) (fun i _ => f i)).2] at p
  exact Finset.prod_ne_zero_iff.mpr fun i hi =>
    scoreAt_live (s i).1 (b i) (Finset.prod_ne_zero_iff.mp p i hi)

namespace ChainLimit
variable (h : ChainLimit q G t r e) (m : MS (q.a G r mid) e)
include h

omit [DecidableEq E] [DecidableEq I] in
include m in
theorem amplified (i j y) :
    Bdd (e⁻¹ * G (q.site 0) y (q.left mid i j)) := by
  rw [← div_eq_inv_mul]
  exact ((h.seen _ _ y).trans (m i j)).div

omit [DecidableEq E] [DecidableEq I] in
include m in
theorem first_bdd {z : Local E I K} (b : boundedRows z) : MB (e⁻¹ • q.a G z mid) := by
  intro i j
  change Bdd (e⁻¹ * read (z (q.site 0)) (fun y => G (q.site 0) y (q.left mid i j)))
  rw [← read_scale]
  exact read_bdd (fun y => h.amplified m _ _ y) (b _)

omit [DecidableEq E] in
include m in
theorem resolution (g b c : Form) :
    ∃ u v : J → ℝ, ∀ j k,
    RingTensor.sq (fun l => g (q.magnify G e (t l)) * b (q.second G (t l) j) * c (q.third G (t l) k))
      = u j*v k ∧
      (g (q.first G e r)*b (q.second G r j)*c (q.third G r k) ≠ 0 → u j*v k ≠ 0) := by
  let A := columnForm (G (q.site 0)) (q.left mid) e⁻¹ g
  let U (j) := columnForm (G (q.site 1)) (q.middle (labels j)) 1 b
  let V (k) := columnForm (G (q.site 2)) (q.right (altLabels k)) 1 c
  let W j k := q.panel G A (U j) (V k)
  have one (i : E) (p : M I) (a b y) : Bdd (1 * G i y (p a b)) := by rw [one_mul]; exact h.bdd _ _ _
  have a : supportedAt (G (q.site 0)) A := column_supported _ (h.amplified m) g
  have u (j) : supportedAt (G (q.site 1)) (U j) := column_supported _ (one _ _) b
  have v (k) : supportedAt (G (q.site 2)) (V k) := column_supported _ (one _ _) c
  have sup (j k) : supportedBy G (W j k) := q.panel_support G h.bdd a (u j) (v k)
  have eval (j k) (z : Local E I K) (y : boundedRows z) :
      sh (evals (W j k) z) = g (q.magnify G e z)*b (q.second G z j)*c (q.third G z k) := by
    have l := q.frozen_bdd G h.bdd y
    have l₁ := read_bdd a.1 (y (q.site 0))
    have l₂ := read_bdd (u j).1 (y (q.site 1))
    have l₃ := read_bdd (v k).1 (y (q.site 2))
    unfold W
    rw [Tripod.read_panel,sh_mul ((l.mul l₁).mul l₂) l₃,sh_mul (l.mul l₁) l₂,sh_mul l l₁]
    unfold A U V
    rw [column_eval _ _ (h.amplified m) _ y,column_eval _ _ (one _ _) _ y,
      column_eval _ _ (one _ _) _ y,one_smul,one_smul,Tripod.magnify,map_smul,smul_eq_mul]
    rfl
  let tail := scoreAt (col (G (q.site 3)) q.f) * scoreAt (col (G (q.site 4)) q.g) *
    scoreAt (col (G (q.site 5)) q.h)
  refine ⟨fun j => scoreAt A * scoreAt (U j),fun k => scoreAt (V k) * tail,fun j k => ?_⟩
  have prod : (∏ i, scoreAt (W j k i)) = scoreAt A * scoreAt (U j) * (scoreAt (V k) * tail) := by
    rw [six_prod q.site]
    simp [W,Tripod.panel,keySix,tail,mul_assoc]
  refine ⟨?_,?_⟩
  · rw [← prod,← h.frame.limit (sup _ _)]
    exact congrArg RingTensor.sq (funext fun l => (eval j k _ (h.frame.bounded l)).symm)
  intro live
  rw [← prod]
  apply score_live (sup _ _) h.coeff
  rw [eval j k r h.coeff,Tripod.magnify,map_smul,smul_eq_mul,mul_assoc,mul_assoc]
  rw [mul_assoc (g _)] at live
  exact mul_ne_zero h.main.sh live

end ChainLimit
end RingSix
