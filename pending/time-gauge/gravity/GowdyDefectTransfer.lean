import GowdyDefectControl

/-! # Quantitative passage from the exact transfer matrix to a single null branch -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


variable (A : ℝ) {z : Point}

/-- The two independent quadratures of p + t ∂ₓφ. -/
def e₁ (x : Sample) := (high A x.1).c.p x.2.1 + κ x*x.2.1*(high A x.1).s.q x.2.1
def e₂ (x : Sample) := (high A x.1).s.p x.2.1 - κ x*x.2.1*(high A x.1).c.q x.2.1

theorem actions (x : Sample) (ht : 0 < x.2.1) :
    κ x * (high A x.1).c.q x.2.1 = -A*(raw x).b ∧
    κ x * (high A x.1).s.q x.2.1 = A*(raw x).a ∧
    (high A x.1).c.p x.2.1 = -A*(raw x).d ∧
    (high A x.1).s.p x.2.1 = A*(raw x).c := by
  have hk := K_pos x.1
  obtain ⟨hc,hp⟩ := UV.raw_action zero_lt_one hk zero_lt_one ht (high A x.1).c
  obtain ⟨hs,hr⟩ := UV.raw_action zero_lt_one hk zero_lt_one ht (high A x.1).s
  simp only [high,mode_q_one,mode_p_one,UV.Step.top,UV.Step.bot] at hc hp hs hr
  unfold high raw κ
  refine ⟨?_,?_,?_,?_⟩
  · rw [hc]; field_simp; ring
  · rw [hs]; field_simp; ring
  · field_simp at hp
    linarith
  · field_simp at hr
    linarith

theorem first_error (x : Sample) (ht : 0 < x.2.1) :
    e₁ A x = A * (x.2.1*((step x).a-(step x).d) +
      (x.2.1+1)*((step x).b/κ x)/2) / Real.sqrt x.2.1 := by
  obtain ⟨_,hs,hp,_⟩ := actions A x ht
  rw [e₁,hp,mul_comm (κ x),mul_assoc,hs]
  simp only [step,raw,UV.raw,UV.physical,Real.sqrt_one]
  ring

theorem second_error (x : Sample) (ht : 0 < x.2.1) :
    e₂ A x = A * (x.2.1*((step x).c+(step x).b) +
      (x.2.1*((step x).d/κ x) - (step x).a/κ x)/2 -
      ((step x).b/κ x)*(1/κ x)/4) / Real.sqrt x.2.1 := by
  obtain ⟨hc,_,_,hr⟩ := actions A x ht
  rw [e₂,hr,mul_comm (κ x),mul_assoc,hc]
  simp only [step,raw,UV.raw,UV.physical,Real.sqrt_one]
  ring

theorem first_zero (hz : 0 < z.1) : Tendsto (e₁ A) (near z) (𝓝 0) := by
  obtain ⟨_,hb,_⟩ := entries hz
  have h := (((((at_time z).mul (diagonal_zero hz)).add
    ((((at_time z).add_const 1).mul hb.div_k).div_const 2)).const_mul A).div
      (at_time z).sqrt (Real.sqrt_pos.mpr hz).ne')
  simp only [mul_zero,zero_div,add_zero] at h
  exact h.congr' ((positive hz).mono fun x hx => (first_error A x hx).symm)

theorem second_zero (hz : 0 < z.1) : Tendsto (e₂ A) (near z) (𝓝 0) := by
  obtain ⟨ha,hb,_,hd⟩ := entries hz
  have h := ((((((at_time z).mul (opposite_zero hz)).add
    ((((at_time z).mul hd.div_k).sub ha.div_k).div_const 2)).sub
      ((hb.div_k.mul (inv_limit z)).div_const 4)).const_mul A).div
        (at_time z).sqrt (Real.sqrt_pos.mpr hz).ne')
  simp only [mul_zero,zero_div,add_zero,sub_zero] at h
  exact h.congr' ((positive hz).mono fun x hx => (second_error A x hx).symm)

#print axioms actions
#print axioms first_zero
#print axioms second_zero

end ADM.Gowdy.Defect
