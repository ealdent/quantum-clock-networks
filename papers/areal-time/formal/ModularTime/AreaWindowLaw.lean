import ModularTime.AreaWindowWorst

/-! Full trichotomy for the sharp clock-window probability at positive
integrated mass fraction strictly below one. The upper bound includes
every interior retained point, and the extremum is attained at the cut. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set Filter Topology
set_option maxHeartbeats 1650000
variable {x y L e : ℝ}

theorem ground_inside (hx : left x) (hy : y ∈ Icc x (1-x))
    {A B : Profile y} (h : Allowed (π^2) e A B) : share A B ≤ e := by
  have ht := (node_bounds hx).1
  have hz : price y (π^2) = 0 := by
    rw [(section_info hx ht hy).2.1,wave,if_pos (sq_pos_of_pos pi_pos),
      Real.sqrt_sq pi_pos.le,mul_one,sin_pi,zero_div,zero_div]
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := ends hx hy ht
  have hd : HasDerivAt (price y) (-lengthSq y (π^2)) (π^2) := by
    rw [lengthSq,neg_add]
    exact (edge_deriv h1 h2).fun_add (edge_deriv h3 h4)
  have rigid (a b : Profile y) (hk : a.k+b.k ≤ π^2*(a.m+b.m)) :
      a.m = a.p*lengthSq y (π^2) := by
    have hg := b.inner_bound hx hy ht
    rw [hz,zero_mul] at hg
    have hm : IsLocalMax (fun c => price y c*a.p+c*a.m) (π^2) := by
      change ∀ᶠ c in 𝓝 (π^2), _ ≤ _
      filter_upwards [eventually_lt_nhds ht] with c hc
      rw [hz,zero_mul,zero_add]
      linarith only [a.inner_bound hx hy hc,hk,hg]
    have he := hm.hasDerivAt_eq_zero ((hd.mul_const a.p).fun_add
      ((hasDerivAt_id' (π^2)).mul_const a.m))
    linarith only [he]
  have ha := rigid A B h.motion
  have hb := rigid B A (by linarith only [h.motion])
  have hh := h.norm
  rw [ha,hb,← add_mul] at hh
  have hp := pos_of_mul_pos_right hh h.present.le
  rw [share,div_le_iff₀ h.present]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,add_mul,← ha,← hb]
  exact h.excitation

def Sharp (x L e p : ℝ) : Prop :=
  (∃ A B : Profile x, Allowed L e A B ∧ share A B = p) ∧
  (∀ y ∈ Icc x (1-x), ∀ A B : Profile y, Allowed L e A B → share A B ≤ p)

theorem trichotomy (hx : left x) (he : e ∈ Ioo (0:ℝ) 1) (hl : π^2 ≤ L) :
    (L = π^2 ∧ Sharp x L e e) ∨
    (Regime x L e ∧ ∃ t ∈ Ioo (low L e) (high x L e),
      IsMaxOn (odds x L e) (Icc (low L e) (high x L e)) t ∧
      Sharp x L e (1/(1+odds x L e t))) ∨
    ((1-e)*node x+e*π^2 ≤ L ∧ Sharp x L e 1) := by
  rcases hl.eq_or_lt with rfl | h
  · exact Or.inl ⟨rfl,ground_exact hx he,fun _ hy _ _ ha => ground_inside hx hy ha⟩
  right
  rcases lt_or_ge L ((1-e)*node x+e*π^2) with h' | h'
  · have hr : Regime x L e := ⟨hx,he,h,h'⟩
    obtain ⟨t,ht,hm,A,B,ha,hs,hw⟩ := hr.worst
    rw [hs] at hw
    exact Or.inl ⟨hr,t,ht,hm,⟨A,B,ha,hs⟩,hw⟩
  exact Or.inr ⟨h',node_exact hx he h',fun _ _ _ _ ha => share_le_one ha⟩

theorem certain_iff (hx : left x) (he : e ∈ Ioo (0:ℝ) 1) (hl : π^2 ≤ L) :
    (∃ y ∈ Icc x (1-x), ∃ A B : Profile y, Allowed L e A B ∧ share A B = 1) ↔
      (1-e)*(node x-π^2) ≤ L-π^2 := by
  constructor
  · rintro ⟨y,hy,A,B,ha,hs⟩
    rcases trichotomy hx he hl with ⟨_,h⟩ | ⟨hr,t,ht,_,h⟩ | ⟨h,_⟩
    · linarith only [h.2 y hy A B ha,hs,he.2]
    · have hh := h.2 y hy A B ha
      have hj := hr.positive ht
      rw [hs,le_div_iff₀ (by positivity)] at hh
      linarith only [hh,hj]
    linarith only [h]
  intro h
  exact ⟨x,left_mem_Icc.mpr (by linarith only [hx.2]),node_exact hx he (by linarith only [h])⟩

end ModularTime.Gowdy.Window
