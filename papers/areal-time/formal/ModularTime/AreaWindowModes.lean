import ModularTime.AreaWindowAction

/-! Explicit regular solutions in the three spectral regimes and the
sharp Dirichlet constant on an interval of arbitrary positive length. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1600000
variable {T b k : ℝ} {F f : ℝ → ℝ}

def wave (b t : ℝ) : ℝ :=
  if 0 < b then sin (√b*t)/√b else
  if b < 0 then sinh (√(-b)*t)/√(-b) else t

def speed (b t : ℝ) : ℝ :=
  if 0 < b then cos (√b*t) else
  if b < 0 then cosh (√(-b)*t) else 1

theorem solves (b : ℝ) : Solution b (wave b) (speed b) := by
  have hr {k : ℝ} (x : ℝ) : HasDerivAt (fun t => k*t) k x := by
    simpa using (hasDerivAt_id' x).const_mul k
  unfold wave speed
  rcases lt_trichotomy 0 b with h|rfl|h
  · have hp := Real.sqrt_pos.mpr h
    simp only [if_pos h]
    refine ⟨by simp,fun x => ?_,fun x => ?_⟩
    · convert ((hr (k:=√b) x).sin.div_const √b) using 1
      field_simp
    convert (hr (k:=√b) x).cos using 1
    field_simp
    rw [Real.sq_sqrt h.le]
  · simp only [lt_self_iff_false,if_false,neg_zero]
    exact ⟨rfl,fun x => hasDerivAt_id' x,fun x => by simpa using hasDerivAt_const x (1:ℝ)⟩
  have hp := Real.sqrt_pos.mpr (neg_pos.mpr h)
  simp only [if_neg (not_lt.mpr h.le),if_pos h]
  refine ⟨by simp,fun x => ?_,fun x => ?_⟩
  · convert ((hr (k:=√(-b)) x).sinh.div_const √(-b)) using 1
    field_simp
  convert (hr (k:=√(-b)) x).cosh using 1
  field_simp
  rw [Real.sq_sqrt (neg_pos.mpr h).le,neg_mul]

def first (T : ℝ) := (π/T)^2

theorem admissible (ht : 0 < T) (hb : b < first T) :
    ∃ L > T, ∀ y ∈ Ioo 0 L, 0 < wave b y := by
  rcases lt_trichotomy 0 b with h|rfl|h
  · have hp := Real.sqrt_pos.mpr h
    have ha := (Real.sqrt_lt' (div_pos pi_pos ht)).mpr hb
    refine ⟨π/√b, (lt_div_iff₀ hp).mpr (by rw [mul_comm]; exact (lt_div_iff₀ ht).mp ha),?_⟩
    intro y hy
    rw [wave,if_pos h]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hy.1)
      (by rw [mul_comm]; exact (lt_div_iff₀ hp).mp hy.2)) hp
  · exact ⟨T+1,by linarith,fun y hy => by simpa [wave] using hy.1⟩
  refine ⟨T+1,by linarith,?_⟩
  intro y hy
  rw [wave,if_neg (not_lt.mpr h.le),if_pos h]
  have hp := Real.sqrt_pos.mpr (neg_pos.mpr h)
  exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hp hy.1)) hp

theorem wave_pos (ht : 0 < T) (hb : b < first T) : 0 < wave b T := by
  obtain ⟨L,hL,h⟩ := admissible ht hb
  exact h T ⟨ht,hL⟩

def edge (b T : ℝ) := speed b T / wave b T

theorem Arc.edge_bound (h : Arc T F f) (ht : 0 < T) (hb : b < first T) :
    edge b T * F T^2 ≤ cost T b F f := by
  obtain ⟨L,hL,hp⟩ := admissible ht hb
  exact h.endpoint ht (solves b) hL hp

theorem edge_attained (ht : 0 < T) (hb : b < first T) :
    cost T b (wave b) (speed b) = edge b T * wave b T^2 := by
  rw [(solves b).equality ht.le,edge]
  have := wave_pos ht hb
  field_simp

theorem Arc.poincare (h : Arc T F f) (ht : 0 < T) (hz : F T = 0) :
    first T*mass T F ≤ mass T f := by
  have hlim : Tendsto (fun b => b*mass T F) (𝓝[<] first T) (𝓝 (first T*mass T F)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hh := h.edge_bound ht (show b < first T from hb)
  rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero,cost] at hh
  exact sub_nonneg.mp hh

theorem first_attained (ht : 0 < T) :
    wave (first T) T = 0 ∧ cost T (first T) (wave (first T)) (speed (first T)) = 0 := by
  have hp := div_pos pi_pos ht
  have h : wave (first T) T = 0 := by
    rw [wave,first,if_pos (sq_pos_of_pos hp),Real.sqrt_sq hp.le,div_mul_cancel₀ _ ht.ne',
      Real.sin_pi,zero_div]
  exact ⟨h,by rw [(solves _).equality ht.le,h,mul_zero]⟩

end ModularTime.Gowdy.Window
