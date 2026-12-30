import ModularTime.GowLeading

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

variable {u v : ℝ} {p q' : ℕ → ℝ} {j : ℕ → ℕ}

theorem quiet (d : sin (t-s)=0) (n : ℕ) : sn s t (tick n)=0 := by
  rw [sn_tick]
  induction n with
  | zero => simpa using d
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,d,ih]
    ring

theorem still (d : sin (t-s)=0) (n : ℕ) :
    guess s t (tick n)=main s⁻¹ t⁻¹ (tick n) := by
  unfold guess fit
  rw [quiet d]
  simp [rotation]

theorem resolved (a : Spectrum s t p) (d : sin (t-s)=0)
    (top : Tendsto j atTop atTop) (r : Returns j (t-s)) :
    Tendsto (fun n => (p (j n)-main s⁻¹ t⁻¹ (tick (j n)))/(tick (j n))^6)
      atTop (𝓝 0) := by
  simp_rw [← still d]
  apply expansion (c:=1) (d:=0) (small_tick.comp top)
    (fun n => tick_pos (j n)) (fun n => a (j n))
  · change Tendsto (fun n => cs s t (tick (j n))) _ _
    simp only [cs_tick]
    exact r.1
  · change Tendsto (fun n => sn s t (tick (j n))) _ _
    simp only [sn_tick]
    exact r.2

theorem compare_main (a : Spectrum s t p) (b : Spectrum u v q')
    (same : Indistinguishable p q') (d : sin (t-s)=0) (d' : sin (v-u)=0) :
    ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ Tendsto w atTop (𝓝 0) ∧
      Tendsto (fun n => (main s⁻¹ t⁻¹ (w n)-main u⁻¹ v⁻¹ (w n))/(w n)^6) atTop (𝓝 0) := by
  obtain ⟨k,top,f,g⟩ := simultaneous (t-s) (v-u)
  refine ⟨tick ∘ k,fun n => tick_pos (k n),small_tick.comp top,?_⟩
  unfold Indistinguishable at same
  have w := ((same.comp top).sub (resolved a d top f)).add (resolved b d' top g)
  rw [sub_zero, zero_add] at w
  refine w.congr (fun n => ?_)
  simp only [Function.comp_apply]
  ring

theorem resolved_eq (a : Spectrum s t p) (b : Spectrum u v q')
    (same : Indistinguishable p q') (d : sin (t-s)=0) (d' : sin (v-u)=0) :
    c₄ s⁻¹ t⁻¹ = c₄ u⁻¹ v⁻¹ ∧ c₆ s⁻¹ t⁻¹ = c₆ u⁻¹ v⁻¹ := by
  obtain ⟨w,pos,k,m⟩ := compare_main a b same d d'
  have x : c₂ s⁻¹ t⁻¹=c₂ u⁻¹ v⁻¹ := by unfold c₂;rw [start a b same]
  have r := (m.mul (k.pow 2)).sub ((k.pow 2).mul_const (c₆ s⁻¹ t⁻¹-c₆ u⁻¹ v⁻¹))
  norm_num at r
  have y : c₄ s⁻¹ t⁻¹=c₄ u⁻¹ v⁻¹ := by
    apply sub_eq_zero.mp
    refine tendsto_nhds_unique tendsto_const_nhds (r.congr (fun n => ?_))
    have p := pos n
    unfold main
    rw [x]
    field_simp
    ring
  refine ⟨y,sub_eq_zero.mp ?_⟩
  refine tendsto_nhds_unique tendsto_const_nhds (m.congr (fun n => ?_))
  have p := pos n
  unfold main
  rw [x,y]
  field_simp
  ring

end ModularTime.Gowdy

