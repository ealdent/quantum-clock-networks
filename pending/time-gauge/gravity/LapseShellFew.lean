import LapseShellCayley

/-! # Fixed-lapse test with d+1 labels -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

namespace Cayley
variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CommRing S] {d a : ℕ}

variable (r : Cayley d S) (u : Study S E)
variable {R : ℝ}

omit [InnerProductSpace ℂ E] in
private theorem quad {x y z t : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hz : ‖z‖ ≤ R) (ht : ‖t‖ ≤ R) : ‖x+y-(z-t)‖^2 ≤ 16*R^2 := by
  have h : ‖x+y-(z-t)‖ ≤ 4*R := by
    linarith only [norm_sub_le (x+y) (z-t),norm_add_le x y,norm_sub_le z t,hx,hy,hz,ht]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

theorem defect_bound (hl : r.Local u) (h : r.Bounded u R) (k : Index d) (i : Fin d) :
    (r.table u).defect k i ≤ 64 * R^2 := by
  obtain ⟨D,hD⟩ := hl
  have hL (p : S) : u.hit r.L p = D (r.L*p) + u.base r.L p :=
    sub_eq_iff_eq_add.mp (hD _ (.inl rfl) p)
  have hM (p : S) : u.hit (r.M i) p = D (r.M i*p) + u.base (r.M i) p :=
    sub_eq_iff_eq_add.mp (hD _ (.inr ⟨i,rfl⟩) p)
  have bL := h _ (.inl rfl)
  have bM := h _ (.inr ⟨i,rfl⟩)
  have A : ‖(r.edge u k i).1‖^2 ≤ 16*R^2 := by
    refine le_trans (le_of_eq (congrArg (fun v : E => ‖v‖^2) ?_))
      (quad (bM k _ (.inr rfl)) (bM (next k i) _ (.inr rfl))
        (bL k _ (.inl rfl)) (bL (next k i) _ (.inl rfl)))
    have he := congrArg D (r.sin k i)
    rw [mul_add,mul_sub,map_add,map_sub] at he
    simp only [edge,hM,hL]
    calc
      _ = (D (r.M i * r.w.s k) + D (r.M i * r.w.s (next k i)) -
        (D (r.L * r.w.c k) - D (r.L * r.w.c (next k i)))) +
        (u.base (r.M i) (r.w.s k) + u.base (r.M i) (r.w.s (next k i)) -
        (u.base r.L (r.w.c k) - u.base r.L (r.w.c (next k i)))) := by abel
      _ = _ := by rw [he,sub_self,zero_add]
  have B : ‖(r.edge u k i).2‖^2 ≤ 16*R^2 := by
    simp only [edge]
    rw [norm_sub_rev]
    refine le_trans (le_of_eq (congrArg (fun v : E => ‖v‖^2) ?_))
      (quad (bM k _ (.inl rfl)) (bM (next k i) _ (.inl rfl))
        (bL (next k i) _ (.inr rfl)) (bL k _ (.inr rfl)))
    have he := congrArg D (r.cos k i)
    rw [mul_add,mul_sub,map_add,map_sub] at he
    simp only [hM,hL]
    calc
      _ = (D (r.M i * r.w.c k) + D (r.M i * r.w.c (next k i)) -
        (D (r.L * r.w.s (next k i)) - D (r.L * r.w.s k))) +
        (u.base (r.M i) (r.w.c k) + u.base (r.M i) (r.w.c (next k i)) -
        (u.base r.L (r.w.s (next k i)) - u.base r.L (r.w.s k))) := by abel
      _ = _ := by rw [he,sub_self,zero_add]
  rw [defect_eq,power]
  linarith only [A,B]

theorem necessary (hd : 0 < d) (he : 2 ≤ d+a) (hl : r.Local u) (h : r.Bounded u R)
    (hm : (r.table u).Mass a) {b : ℝ} (hb : 0 < b) (hk : (r.table u).Contact b) (C : ℝ) :
    ∃ᶠ k in cofinite, ∃ i, C * height k^(d+a-1) < r.combined u k i := by
  simp_rw [←r.skew_eq]
  exact (r.table u).critical_skew hd he hm hb hk (r.back_bound u h)
    (r.defect_bound u hl h) C

/-- Only the probes at k or k+eᵢ enter the spatial form. -/
def Spatial (b : ℕ) (C : ℝ) : Prop := ∀ k i p q,
  (p = r.w.s k ∨ p = r.w.s (next k i)) →
  (q = r.w.c k ∨ q = r.w.c (next k i)) →
  |r.form u i p q| ≤ C * height k ^ b

theorem no_fixed (hd : 0 < d) (he : 2 ≤ d+a) (hl : r.Local u) (h : r.Bounded u R)
    (hm : (r.table u).Mass a) {b : ℝ} (hb : 0 < b) (hk : (r.table u).Contact b)
    {C : ℝ} (hs : r.Spatial u (d+a-1) C) : False := by
  obtain ⟨k,i,hi⟩ := (r.necessary u hd he hl h hm hb hk (4*C)).exists
  unfold combined at hi
  have hh := hs k i
  linarith only [hi,(abs_le.mp (hh _ _ (.inl rfl) (.inl rfl))).2,
    (abs_le.mp (hh _ _ (.inl rfl) (.inr rfl))).2,
    (abs_le.mp (hh _ _ (.inr rfl) (.inl rfl))).2,
    (abs_le.mp (hh _ _ (.inr rfl) (.inr rfl))).2]

end Cayley
#print axioms Cayley.defect_bound
#print axioms Cayley.necessary
#print axioms Cayley.no_fixed
end ADM.LapseShell
