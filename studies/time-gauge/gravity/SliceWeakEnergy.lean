import SliceDomain

/-! # A single nonzero weak rate and the energy expectations -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {Y V : Op E} {t r a : ℝ}
  {x w : E}

variable {K : Hamiltonian E}

theorem WeakRate.hermitian (hd : WeakRate Z V t) (hz : ∀ s, IsSelfAdjoint (Z s)) :
    IsSelfAdjoint V := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  have hc : HasDerivAt (fun s => conj ⟪y,Z s x⟫_ℂ) (conj ⟪y,V x⟫_ℂ) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hd y x)
  have he (s : ℝ) : conj ⟪y,Z s x⟫_ℂ = ⟪x,Z s y⟫_ℂ :=
    (inner_conj_symm _ _).trans ((hz s).isSymmetric _ _)
  simp_rw [he,inner_conj_symm] at hc
  exact hc.unique (hd x y)

theorem Hamiltonian.At.energy (hk : K.At U t) (hi : ∀ x y, ⟪U t x,U t y⟫_ℂ = ⟪x,y⟫_ℂ)
    (x : ↥K.D) (hx : ‖x.val‖ ≠ 0) (e : ℝ)
    (he : (⟪x.val,K.H x⟫_ℂ).re = e * ‖x.val‖^2) :
    Attains U t e := by
  apply Attains.scale hx (hk x)
  rw [inner_smul_right,hi]
  simpa using he

theorem Orbit.unrestricted (ho : Orbit U Y Z) (hk : K.At U t) (hd : WeakRate Z V t)
    (hc : Commute (Z t) V) (hn : V ≠ 0) (e : ℝ) : Attains U t e := by
  obtain ⟨v,hv,hdv⟩ := detect_dense K.dense (hd.hermitian ho.hermitian) hn
  have hn : ‖v‖ ≠ 0 := by
    intro h
    rw [norm_eq_zero.mp h,inner_zero_left,Complex.zero_re] at hdv
    exact hdv rfl
  let x : ↥K.D := ⟨v,hv⟩
  let a := (e * ‖v‖^2 - (⟪v,K.H x⟫_ℂ).re) / (⟪v,V v⟫_ℂ).re
  obtain ⟨y,hy,he⟩ := K.kick_action (ho.preserves hk hd) hc x a
  apply hk.energy (ho.inner t) y _ e
  · rw [he,hy,kick_inner a (ho.hermitian t),kick_norm a (ho.hermitian t),inner_add_right,
      inner_smul_right,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    change (⟪v,K.H x⟫_ℂ).re + a * (⟪v,V v⟫_ℂ).re = e * ‖v‖^2
    rw [show a * (⟪v,V v⟫_ℂ).re = _ from div_mul_cancel₀ _ hdv]
    ring
  · rw [hy,kick_norm a (ho.hermitian t)]
    exact hn
#print axioms WeakRate.hermitian
#print axioms Hamiltonian.At.energy
#print axioms Orbit.unrestricted

end ADM.Slice
