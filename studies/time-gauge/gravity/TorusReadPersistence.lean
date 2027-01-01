import TorusReadMoving

/-! # One closed interval, one orientation and one inverse stability constant -/
noncomputable section
namespace ADM.Quantum.TorusRead
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 950000


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

variable {α : Type} {l : Filter α} {s a b : ℝ}
    (A : Path E) (κ : ℝ) (p x : E)

theorem persistent (F : α → Path E) (hs : s ∈ Ioo a b)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ r ∈ Icc a b, ‖(F i).H r - A.H r‖ < ε)
    {v : ℝ} (hd : HasDerivAt (read A κ s p x) v s) (hne : v ≠ 0) :
    ∃ r > 0, window s r ⊆ Ioo a b ∧ Ramp (read A κ s p x) s r v ∧
      ∀ᶠ i in l, Ramp (read (F i) κ s p x) s r v := by
  have hm : ∀ᶠ y in 𝓝 v, |y-v| < |v|/2 := by
    filter_upwards [Metric.ball_mem_nhds v (half_pos (abs_pos.mpr hne))] with u hu
    exact hu
  have hA := (deriv_continuous A κ s p x).tendsto s
  have hF := derivative_limit A κ p x F hs h
  rw [hd.deriv] at hA hF
  obtain ⟨Q,hQ,T,hT,hQT⟩ := eventually_prod_iff.mp (hF.eventually hm)
  have hh : ∀ᶠ u in 𝓝 s, u ∈ Ioo a b := Ioo_mem_nhds hs.1 hs.2
  have hnear := hh.and ((hA.eventually hm).and hT)
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  rw [Real.closedBall_eq_Icc] at hsub
  have hsmooth (B : Path E) : Differentiable ℝ (read B κ s p x) :=
    fun u => (read_derivative B κ s u p x).differentiableAt
  refine ⟨r,hr,fun _ hu => (hsub hu).1,⟨hr,hne,hsmooth A,fun _ hu => (hsub hu).2.1⟩,?_⟩
  filter_upwards [hQ] with i hi
  exact ⟨hr,hne,hsmooth _,fun _ hu => hQT hi (hsub hu).2.2⟩

theorem local_ramp {v : ℝ} (hd : HasDerivAt (read A κ s p x) v s) (hne : v ≠ 0) :
    ∃ r > 0, Ramp (read A κ s p x) s r v := by
  have hs : s ∈ Ioo (s-1) (s+1) := ⟨sub_lt_self _ zero_lt_one,lt_add_one _⟩
  obtain ⟨r,hr,_,h,_⟩ := persistent A κ p x (l:=atTop) (fun _ : ℕ => A) hs
    (fun ε he => Eventually.of_forall fun _ _ _ => by simpa using he) hd hne
  exact ⟨r,hr,h⟩

#print axioms persistent
#print axioms local_ramp

end ADM.Quantum.TorusRead
