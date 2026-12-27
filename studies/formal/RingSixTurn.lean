import Formal.RingSixPath

/-!
Rescale the two cross panels independently. In both limits each row
remains visible. The common two-dimensional span then rules out all
relative rates at which the terminal link can lose rank.
-/
noncomputable section
namespace RingSix.Corridor

def factor (e : K) (N : Bend K) (R : D → M K) (i : D) :=
  ell N R i * width R (flip i) / e

def Y (e : K) (U : H → M K) (W : D → D → V K) (N : Bend K) (R : D → M K) (i : D) :=
  pencil U (stretch (factor e N R i) (W i (flip i)))

variable {e : K} {U : H → M K} {W : D → D → V K} {N : Bend K} {R : D → M K}
  (p : Corridor e U W N R)
include p

theorem measure (i h a b) :
    dot (Y e U W N R i h) (act (N i a) (R (flip i) b)) ≍ₛ
      ell N R i * width R (flip i) := by
  rw [Y,pencil,act_scale,dot_stretch]
  have q := (same_refl (factor e N R i)).mul (p.peak.off_order i h a b)
  rwa [factor,div_mul_cancel₀ _ p.peak.nz] at q

theorem carried (i h a) :
    VS (act (trn (N i a)) (Y e U W N R i h)) (ell N R i) := by
  have q (b) : dot (act (trn (N i a)) (Y e U W N R i h)) (R (flip i) b) ≼ₛ
      ell N R i * width R (flip i) := by
    rw [dot_comm,← transpose]
    exact (p.measure i h a b).low
  exact solve_frame_aux (p.leaf _ _) (p.leaf _ _) (q (flip i)) (q (flip (flip i)))
    (p.width_ne (flip i))
where
  solve_frame_aux {r v z : V K} {b : K} (r₁ : VB r) (r₂ : VB v)
      (h : dot z r ≼ₛ b*wedge r v) (g : dot z v ≼ₛ b*wedge r v)
      (ne : wedge r v ≠ 0) : VS z b := by
    have x := solve_small r₁ r₂ h g ne
    rwa [mul_div_cancel_right₀ _ ne] at x

theorem u_carry (i h) : dot (Y e U W N R i h) (u N R i) ≼ₛ ell N R i := by
  rw [u,transpose]
  exact (p.leaf i i).trn_mul (p.carried i h i)

theorem y_bdd (i h) : VB (Y e U W N R i h) := by
  have q := p.columns i
  apply solve_bdd q.main (q.entries p.peak.small p.peak.nz)
    ((p.u_carry i h).bdd (p.ell_bdd i)) _ (p.d_ne i)
  change dot _ (act _ _) ≼ₛ d N R i
  rw [transpose,dot_comm,← p.ell_id]
  exact (p.carried _ _ _).dot (p.rim.entries p.peak.small p.peak.nz _)

theorem live (i h) : near (Y e U W N R i) h ≠ 0 := by
  have q := p.measure i h (flip i) (flip (flip i))
  have f := p.rim.entries p.peak.small p.peak.nz (flip i)
  have d := f.through (A := N i (flip i)) fun j => ⟨p.off_n i j 0,p.off_n i j 1⟩
  exact (alive_test (p.y_bdd i h) d (mul_ne_zero (p.ell_ne i) (p.width_ne _)) q).sv_ne

theorem spans (i) :
    Mix (near (Z U W i)) (near (Z U W (flip i))) (near (Y e U W N R i)) := by
  exact pencil_mix (p.mark i) (p.mark (flip i)) (flip_ne i).symm
    (p.bound i) (p.bound (flip i)) (p.y_bdd i)

theorem ell_strong (i) : Strong (ell N R i) := by
  obtain ⟨h,n⟩ := (p.mark i).visible (p.mark (flip i)) (flip_ne i).symm (p.spans i)
    (p.live i mid)
  have q := p.y_bdd i h
  have u := (p.columns i).main
  rw [near,← sh_dot q u,(q.dot u).sh_ne] at n
  exact (p.u_carry i h).strong n (p.ell_bdd _)

theorem no_wide (i) : Tiny (width R i) := by
  apply (p.width_bdd i).cases.resolve_right
  intro q
  have sd := (p.ell_strong i).mul q
  rw [p.ell_id] at sd
  have a := p.silent i sd
  have m := p.spans i
  have d := (p.mark (flip i)).force_rank (flip_ne _).symm m (p.live _ _) a
  have hw := p.width_bdd (flip i)
  rcases hw.cases with g|g
  · let r := R (flip i) (flip i)
    let v := act (N i i) r
    have n : sv v ≠ 0 := by
      have detN : det (sm (N i i)) ≠ 0 := by
        rw [← sh_det (p.turn i i)]
        exact ((p.off_det i).strong (p.ell_strong i)).sh
      have nr : sv r ≠ 0 := (p.rim (flip i)).alive.sv_ne
      rw [show v = act (N i i) r from rfl,sh_act (p.turn _ _) (p.leaf _ _)]
      intro k
      exact detN (dot_zero (z := sv r) (by rw [dot_comm]; exact congrFun k 0)
        (by rw [dot_comm]; exact congrFun k 1) nr)
    have k (h) : dot (sv v) (near (Y e U W N R i) h) = 0 := by
      rw [dot_comm,near,← sh_dot (p.y_bdd _ _) ((p.turn i i).act (p.leaf _ _))]
      exact ((p.measure i h i (flip i)).tiny ((p.ell_bdd _).mul_tiny g)).sh
    exact d (dot_zero (k _) (k _) n)
  · have sd' := (p.ell_strong (flip i)).mul g
    rw [p.ell_id] at sd'
    obtain ⟨x,y,h⟩ := m
    apply p.live i mid
    funext j
    have f := h mid j
    rw [a mid (mid_ne _),p.silent _ sd' mid (mid_ne _)] at f
    simpa using f.symm

theorem close (i : D) : False := by
  have tiny := (p.ell_bdd i).mul_tiny (p.no_wide i)
  rw [p.ell_id] at tiny
  let s := flip i
  let z := act (trn (N i s)) (Y e U W N R i mid)
  have bz : VB z := (p.turn _ _).trn.act (p.y_bdd _ _)
  have n : sv z ≠ 0 := by
    have f := p.measure i mid s (flip s)
    rw [transpose] at f
    have q : dot z (R s (flip s)) ≍ₛ width R s := by
      rw [dot_comm]
      exact f.trans ((same_refl _).left (p.ell_strong i))
    exact (alive_test bz (p.rim.entries p.peak.small p.peak.nz s) (p.width_ne s) q).sv_ne
  have f (j) : Tiny (dot z (R j j)) → dot (sv z) (sv (R j j)) = 0 := by
    intro t
    rw [← sh_dot bz (p.leaf j j)]
    exact t.sh
  have r : wedge (sv (R i i)) (sv (R s s)) = 0 := by
    apply dot_zero _ _ n
    · apply f
      unfold z
      rw [dot_comm,← transpose]
      exact ((p.y_bdd i mid).trn_mul (p.off_both i i)).tiny tiny
    · apply f
      unfold z
      rw [dot_comm,← transpose]
      exact (p.measure i mid s s).tiny ((p.ell_bdd i).mul_tiny (p.no_wide s))
  obtain ⟨h,g⟩ := (p.mark i).visible (p.mark s) (flip_ne _).symm (p.spans i) (p.live i mid)
  let w := act (trn (N i i)) (Y e U W N R i h)
  have b : VB w := (p.turn i i).trn.act (p.y_bdd i h)
  have f : dot (sv w) (sv (R s s)) = 0 := by
    rw [← sh_dot b (p.leaf s s)]
    unfold w
    rw [dot_comm,← transpose]
    exact ((p.measure i h i s).tiny ((p.ell_bdd i).mul_tiny (p.no_wide s))).sh
  have e : dot (sv w) (sv (R i i)) ≠ 0 := by
    rw [← sh_dot b (p.leaf i i)]
    unfold w
    rw [dot_comm,← transpose,sh_dot (p.y_bdd i h) ((p.turn i i).act (p.leaf i i))]
    exact g
  exact (p.rim s).alive.sv_ne (wedge_zero (by rw [wedge_swap,r,neg_zero]) f e)

end RingSix.Corridor

namespace RingSix

theorem no_path {e : K} {U : H → M K} {W : D → D → V K} {N : Bend K} {R : D → M K}
    (peak : Peaks e (path U W N R)) (top : ∀ h, MB (U h))
    (middle : BoundedTwo W) (turn : ∀ t a, MB (N t a)) (leaf : ∀ t, MB (R t)) : False :=
  (Corridor.mk top middle turn leaf peak).close 0

end RingSix
