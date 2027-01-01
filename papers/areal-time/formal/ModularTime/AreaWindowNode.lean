import ModularTime.AreaWindowExact

/-! The low and high ends of the sharp conditional probability.
Differentiate the supporting inequality at the first eigenvalue for
rigidity. At the other end give the actual path with an internal node. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1600000
variable {x L e T : ℝ}

theorem Profile.minimum (a : Profile x) (hx : left x) : π^2*a.m ≤ a.k := by
  have h := a.bound hx (node_bounds hx).1
  rw [price_zero hx,zero_mul] at h
  exact sub_nonneg.mp h

theorem Profile.rigid (a : Profile x) (hx : left x) (ha : a.k = π^2*a.m) :
    a.m = a.p*lengthSq x (π^2) := by
  have h : IsLocalMax (fun b => price x b*a.p+b*a.m) (π^2) := by
    change ∀ᶠ b in 𝓝 (π^2), _ ≤ _
    filter_upwards [eventually_lt_nhds (node_bounds hx).1] with b hb
    rw [price_zero hx,zero_mul,zero_add]
    linarith only [a.bound hx hb,ha]
  have hd := h.hasDerivAt_eq_zero (((price_deriv hx (node_bounds hx).1).mul_const a.p).fun_add
    ((hasDerivAt_id' (π^2)).mul_const a.m))
  linarith only [hd]

theorem ground_upper (hx : left x) {a b : Profile x} (h : Allowed (π^2) e a b) :
    share a b ≤ e := by
  have ha := a.rigid hx (by linarith only [a.minimum hx,b.minimum hx,h.motion])
  have hb := b.rigid hx (by linarith only [a.minimum hx,b.minimum hx,h.motion])
  have hh := h.norm
  rw [ha,hb,← add_mul] at hh
  have hp := pos_of_mul_pos_right hh h.present.le
  rw [share,div_le_iff₀ h.present]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,add_mul,← ha,← hb]
  exact h.excitation

theorem ground (hx : left x) {r : ℝ} (hr : 0 < r) :
    ∃ A : Profile x, 0 < A.p ∧ A.m = r ∧ A.k = π^2*r := by
  have hn := (node_bounds hx).1
  obtain ⟨B,hp,hm,hk⟩ := attain hx hn one_pos
  rw [price_zero hx,mul_zero] at hk
  have h := B.kinetic hx (by rw [hp]; exact one_pos)
  have hj : 0 < lengthSq x (π^2) := by
    rw [sub_eq_zero.mp hk,hm,one_mul] at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  obtain ⟨A,hp,hm,hk⟩ := attain hx hn (div_pos hr hj)
  rw [div_mul_cancel₀ _ hj.ne'] at hm
  rw [price_zero hx,mul_zero,hm] at hk
  exact ⟨A,hp.symm ▸ div_pos hr hj,hm,sub_eq_zero.mp hk⟩

theorem ground_exact (hx : left x) (he : e ∈ Ioo (0:ℝ) 1) :
    ∃ A B : Profile x, Allowed (π^2) e A B ∧ share A B = e := by
  obtain ⟨a,ha,ma,ka⟩ := ground hx (sub_pos.mpr he.2)
  obtain ⟨b,hb,mb,kb⟩ := ground hx he.1
  have h := add_pos ha hb
  have hn : a.m+b.m = 1 := by rw [ma,mb,sub_add_cancel]
  refine ⟨a,b,⟨h,hn.symm ▸ one_pos,by rw [hn,mul_one,mb],
    by rw [ka,kb,hn]; exact le_of_eq (by ring)⟩,?_⟩
  have ra := a.rigid hx (by rw [ka,ma])
  have rb := b.rigid hx (by rw [kb,mb])
  rw [ra,rb,← add_mul] at hn
  rw [share,div_eq_iff h.ne',← mb,rb,mul_assoc,mul_comm (lengthSq _ _),hn,mul_one]

theorem first_mass (ht : 0 < T) : 0 < mass T (wave (first T)) := by
  obtain ⟨r,h1,h2⟩ := exists_between ht
  have h3 : first T < first r := pow_lt_pow_left₀
    (div_lt_div_of_pos_left pi_pos h1 h2) (div_pos pi_pos ht).le (by decide)
  unfold mass
  rw [← intervalIntegral.integral_of_le ht.le]
  exact intervalIntegral.integral_pos ht (((solves _).continuous.1.pow 2).continuousOn)
    (fun _ _ => sq_nonneg _) ⟨r,⟨h1.le,h2.le⟩,sq_pos_of_pos (wave_pos h1 h3)⟩

theorem at_node (hx : left x) {r : ℝ} (hr : 0 < r) :
    ∃ A : Profile x, A.p = 0 ∧ A.m = r ∧ A.k = node x*r := by
  have ht : 0 < 1-x := by linarith only [hx.2]
  have hj : 0 < mass (1-x) (wave (node x)) := first_mass ht
  let c := √(mass (1-x) (wave (node x))/r)
  have hm : mass (1-x) (wave (node x))/c^2 = r := by
    unfold c
    rw [Real.sq_sqrt (div_pos hj hr).le]
    field_simp
  have hn : wave (node x) (1-x) = 0 := (first_attained ht).1
  have hk : mass (1-x) (speed (node x)) = node x*mass (1-x) (wave (node x)) :=
    sub_eq_zero.mp (first_attained ht).2
  have hz : Arc x (fun _ => 0) (fun _ => 0) := by
    simpa only [div_zero] using (((solves 0).scale 0).arc x)
  have h0 : mass x (fun _ => 0) = 0 := by simp [mass]
  refine ⟨⟨0,r,node x*r,?_⟩,rfl,rfl,rfl⟩
  refine ⟨_,_,_,_,hz,((solves (node x)).scale c).arc (1-x),?_,?_,?_,?_⟩
  · rw [hn,zero_div]
  · norm_num
  · rw [h0,zero_add,mass_scale,hm]
  rw [h0,zero_add,mass_scale,hk,mul_div_assoc,hm]

theorem share_le_one {a b : Profile x} (ha : Allowed L e a b) : share a b ≤ 1 := by
  rw [share,div_le_iff₀ ha.present,one_mul]
  exact le_add_of_nonneg_left a.pos.1

theorem node_exact (hx : left x) (he : e ∈ Ioo (0:ℝ) 1)
    (hl : (1-e)*node x+e*π^2 ≤ L) :
    ∃ A B : Profile x, Allowed L e A B ∧ share A B = 1 := by
  obtain ⟨a,ha,ma,ka⟩ := at_node hx (sub_pos.mpr he.2)
  obtain ⟨b,hb,mb,kb⟩ := ground hx he.1
  have hn : a.m+b.m = 1 := by rw [ma,mb,sub_add_cancel]
  refine ⟨a,b,⟨by rw [ha,zero_add]; exact hb,hn.symm ▸ one_pos,by rw [hn,mul_one,mb],
    by rw [ka,kb,hn]; linarith only [hl]⟩,?_⟩
  rw [share,ha,zero_add,div_self hb.ne']

end ModularTime.Gowdy.Window
