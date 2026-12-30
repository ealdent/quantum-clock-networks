import ModularTime.GowEndpoints

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
variable {p : ℕ → ℝ}

theorem compact_phase (s t : ℝ) (i : ℕ → ℕ) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∃ c d : ℝ,
      Tendsto (fun n => cs s t (tick (i (j n)))) atTop (𝓝 c) ∧
      Tendsto (fun n => sn s t (tick (i (j n)))) atTop (𝓝 d) := by
  let D := Icc (-1:ℝ) 1
  have h : IsCompact D := isCompact_Icc
  obtain ⟨w,_,j,m,a⟩ := (h.prod h).tendsto_subseq
    (x := fun n => (cs s t (tick (i n)), sn s t (tick (i n))))
    (fun n => ⟨⟨neg_one_le_cos _,cos_le_one _⟩,neg_one_le_sin _,sin_le_one _⟩)
  exact ⟨j,m.tendsto_atTop,w.1,w.2,(continuous_fst.tendsto w).comp a,
    (continuous_snd.tendsto w).comp a⟩

theorem Spectrum.asymptotic (sp : Spectrum s t p) :
    Tendsto (fun n => (p n-guess s t (tick n))/(tick n)^6) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto (fun i hi => ?_)
  obtain ⟨j,hj,c,d,r,g⟩ := compact_phase s t i
  exact ⟨j,expansion (small_tick.comp (hi.comp hj))
    (fun n => tick_pos (i (j n))) (fun n => sp (i (j n))) r g⟩

theorem Spectrum.flat (sp : Spectrum s t p) : Tendsto p atTop (𝓝 1) := by
  refine tendsto_of_subseq_tendsto (fun i hi => ?_)
  obtain ⟨j,hj,c,d,r,g⟩ := compact_phase s t i
  have a := small_tick.comp (hi.comp hj)
  have v := ((carrier a (fun n => tick_pos (i (j n)))
    (fun n => sp (i (j n))) r g).mul (a.pow 2)).add_const 1
  norm_num at v
  refine ⟨j,v.congr (fun n => ?_)⟩
  simp only [div_mul_cancel₀ _ (pow_ne_zero _ (tick_pos _).ne'),
    sub_add_cancel]

theorem Spectrum.resonant (sp : Spectrum s t p) (d : sin (t-s)=0) :
    Tendsto (fun n => (p n-main s⁻¹ t⁻¹ (tick n))/(tick n)^6) atTop (𝓝 0) := by
  simp_rw [← still d]
  exact sp.asymptotic
end ModularTime.Gowdy

