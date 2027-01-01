import LapseShellForm

/-! # Local velocity on fixed lapses controls both errors in the edge flux -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

namespace Study
variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CommRing S] {d a : ℕ}

variable {u : Study S E} {w : Waves d S} {R : ℝ}

theorem pulse_finite (w : Waves d S) : Set.Finite {N | Pulse w N} := by
  apply ((Set.finite_singleton (1:S)).union
    ((Set.finite_range w.C).union (Set.finite_range w.S₁))).subset
  rintro N (rfl|⟨i,rfl|rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl ⟨i,rfl⟩)
  · exact .inr (.inr ⟨i,rfl⟩)

theorem bounded (h : ∀ N, Pulse w N → ∃ R : ℝ, ∀ k p, Mode w k p → ‖u.base N p‖ ≤ R) :
    ∃ R : ℝ, u.Bounded w R := by
  choose! r hr using h
  obtain ⟨C,hC⟩ := ((pulse_finite w).image r).bddAbove
  exact ⟨C,fun N hN k p hp => (hr N hN k p hp).trans (hC ⟨N,hN,rfl⟩)⟩

theorem back_bound (h : u.Bounded w R) (k : Index d) :
    power ((u.table w).back k) ≤ 36 * R^2 := by
  have ht := h 1 (.inl rfl) k
  have hc := pow_le_pow_left₀ (norm_nonneg _) (ht _ (.inl rfl)) 2
  have hs := pow_le_pow_left₀ (norm_nonneg _) (ht _ (.inr rfl)) 2
  change ‖u.base 1 (w.c k)‖^2 + ‖u.base 1 (w.s k)‖^2 ≤ _
  linarith only [hc,hs,sq_nonneg R]

omit [InnerProductSpace ℂ E] in
private theorem tri {x y z : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖x - (y-z)‖^2 ≤ 9*R^2 ∧ ‖x - (y+z)‖^2 ≤ 9*R^2 := by
  have aux (w : E) (h : ‖w‖ ≤ ‖y‖+‖z‖) : ‖x-w‖^2 ≤ 9*R^2 := by
    have hh : ‖x-w‖ ≤ 3*R := by linarith only [norm_sub_le x w,h,hx,hy,hz]
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by ring)
  exact ⟨aux _ (norm_sub_le _ _),aux _ (norm_add_le _ _)⟩

theorem defect_bound (hl : u.Local w) (h : u.Bounded w R) (k : Index d) (i : Fin d) :
    (u.table w).defect k i ≤ 36 * R^2 := by
  obtain ⟨L,hL⟩ := hl
  have h₁ (p : S) : u.hit 1 p = L p + u.base 1 p := by
    have hh := hL 1 (.inl rfl) p
    rw [one_mul] at hh
    exact sub_eq_iff_eq_add.mp hh
  have hC (p : S) : u.hit (w.C i) p = L (w.C i*p) + u.base (w.C i) p :=
    sub_eq_iff_eq_add.mp (hL _ (.inr ⟨i,.inl rfl⟩) p)
  have hS (p : S) : u.hit (w.S₁ i) p = L (w.S₁ i*p) + u.base (w.S₁ i) p :=
    sub_eq_iff_eq_add.mp (hL _ (.inr ⟨i,.inr rfl⟩) p)
  have h₀ := h 1 (.inl rfl)
  have hc := h (w.C i) (.inr ⟨i,.inl rfl⟩)
  have hs := h (w.S₁ i) (.inr ⟨i,.inr rfl⟩)
  have A : ‖u.hit 1 (w.c (next k i)) -
      (u.hit (w.C i) (w.c k) - u.hit (w.S₁ i) (w.s k))‖^2 ≤ 9*R^2 := by
    refine le_trans (le_of_eq (congrArg (fun v : E => ‖v‖^2) ?_))
      (tri (h₀ (next k i) _ (.inl rfl)) (hc k _ (.inl rfl)) (hs k _ (.inr rfl))).1
    rw [h₁,hC,hS,←w.add_c,map_sub]; abel
  have B : ‖u.hit 1 (w.s (next k i)) -
      (u.hit (w.S₁ i) (w.c k) + u.hit (w.C i) (w.s k))‖^2 ≤ 9*R^2 := by
    refine le_trans (le_of_eq (congrArg (fun v : E => ‖v‖^2) ?_))
      (tri (h₀ (next k i) _ (.inr rfl)) (hs k _ (.inl rfl)) (hc k _ (.inr rfl))).2
    rw [h₁,hC,hS,←w.add_s,map_add]; abel
  have C : ‖u.hit (w.C i) (w.c (next k i)) + u.hit (w.S₁ i) (w.s (next k i)) -
      u.hit 1 (w.c k)‖^2 ≤ 9*R^2 := by
    rw [norm_sub_rev]
    refine le_trans (le_of_eq (congrArg (fun v : E => ‖v‖^2) ?_))
      (tri (h₀ k _ (.inl rfl)) (hc (next k i) _ (.inl rfl)) (hs (next k i) _ (.inr rfl))).2
    rw [h₁,hC,hS,←w.sub_c k i,map_add]; abel
  have D : ‖u.hit (w.C i) (w.s (next k i)) - u.hit (w.S₁ i) (w.c (next k i)) -
      u.hit 1 (w.s k)‖^2 ≤ 9*R^2 := by
    rw [norm_sub_rev]
    refine le_trans (le_of_eq (congrArg (fun v : E => ‖v‖^2) ?_))
      (tri (h₀ k _ (.inr rfl)) (hc (next k i) _ (.inr rfl)) (hs (next k i) _ (.inl rfl))).1
    rw [h₁,hC,hS,←w.sub_s k i,map_sub]; abel
  simp only [Array.defect,table,power,Prod.fst_sub,Prod.snd_sub]
  linarith only [A,B,C,D]

theorem necessary (hd : 0 < d) (he : 2 ≤ d+a) (hl : u.Local w) (h : u.Bounded w R)
    (hm : (u.table w).Mass a) {b : ℝ} (hb : 0 < b) (hk : (u.table w).Contact b) (C : ℝ) :
    ∃ᶠ k in cofinite, ∃ i, C * height k^(d+a-1) < (u.table w).skew k i :=
  (u.table w).critical_skew hd he hm hb hk (back_bound h) (defect_bound hl h) C

theorem no_fixed (hd : 0 < d) (he : 2 ≤ d+a) (hl : u.Local w) (h : u.Bounded w R)
    (hm : (u.table w).Mass a) {b : ℝ} (hb : 0 < b) (hk : (u.table w).Contact b)
    {C : ℝ} (hs : u.Spatial w (d+a-1) C) : False := by
  obtain ⟨k,i,hi⟩ := (necessary hd he hl h hm hb hk (4*C)).exists
  exact (not_lt.mpr (spatial_skew u w hs k i)) hi

end Study
#print axioms Study.bounded
#print axioms Study.defect_bound
#print axioms Study.necessary
#print axioms Study.no_fixed
end ADM.LapseShell
