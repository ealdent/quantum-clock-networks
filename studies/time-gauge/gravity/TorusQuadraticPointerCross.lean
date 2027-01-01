import TorusQuadraticPointerTransfer

/-! # Cross-time coherence vanishes uniformly against local tests -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Pointer
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral vacuum vacuum_unit)
open Pair.Sample (signal)
open Sequence (origin)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c r t ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n : ℕ}

variable {P D : End} {x y : ↥neutral} {M B η : ℝ}

private theorem cross_size (x y : ↥neutral) (P : End) :
    ‖⟪x,P y⟫_ℂ‖ ≤ ‖x‖ * (‖P‖ * ‖y‖) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (P.le_opNorm y) (norm_nonneg _))

/-- The estimate holds on vectors of arbitrary norm. In particular,
a compact family need not exclude zero. -/
theorem cross_bound (hD : IsSelfAdjoint D) (hc : Commute D P)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hp : ‖P‖ ≤ B)
    (hr : |r| ≤ a) (ht : |t| ≤ a)
    (h₁ : ‖D x - (signal r:ℂ) • x‖ ≤ η) (h₂ : ‖D y - (signal t:ℂ) • y‖ ≤ η) :
    |r-t| * ‖⟪x,P y⟫_ℂ‖ ≤ (Real.cosh a ^ 2 * (2*M*B)) * η := by
  have hM := (norm_nonneg _).trans hx
  have hB := (norm_nonneg P).trans hp
  have hη := (norm_nonneg _).trans h₁
  have h : ⟪D x,P y⟫_ℂ = ⟪x,D (P y)⟫_ℂ := hD.isSymmetric _ _
  have e : D (P y) = P (D y) := DFunLike.congr_fun hc.eq y
  have he : ((signal r-signal t:ℝ):ℂ) * ⟪x,P y⟫_ℂ =
      ⟪x,P (D y - (signal t:ℂ) • y)⟫_ℂ - ⟪D x - (signal r:ℂ) • x,P y⟫_ℂ := by
    rw [map_sub,map_smul,inner_sub_right,inner_smul_right,inner_sub_left,inner_smul_left,
      Complex.conj_ofReal,Complex.ofReal_sub,h,e]
    ring
  refine (mul_le_mul_of_nonneg_right (Pair.Sample.signal_gap hr ht) (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc (Real.cosh a ^ 2) (2*M*B),← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,he]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (norm_sub_le _ _).trans ((add_le_add (cross_size _ _ _) (cross_size _ _ _)).trans ?_)
  calc
    _ ≤ M * (B * η) + η * (B * M) := by gcongr
    _ = _ := by ring

variable (ρ : TorusQuantum.Width) (w : Window u a)

/-- The detector can be made to commute exactly with the entire ball of
tests supported in a fixed finite region. The two inputs, matched frames
and observation times may vary independently with h. -/
theorem local_cross (hK : IsCompact K) (A : Finset Site) (B : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β γ : ScaleTT.Frame, Pair.Matched s β → Pair.Matched s γ →
      ∀ x ∈ K, ∀ y ∈ K, ∀ r t : Reading a, δ ≤ |r.val-t.val| →
      ∀ P : End, Supported A P → ‖P‖ ≤ B →
      ‖⟪clockU (atPlanck β h) ρ w r x,P (clockU (atPlanck γ h) ρ w t y)⟫_ℂ‖ < ε := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let C := Real.cosh a ^ 2 * (2*(|M|+1)*(|B|+1))
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨n,hA,hn⟩ := ((far A).and
    (actual_uniform ρ w hK (div_pos (half_pos (mul_pos hd he)) hC))).exists
  filter_upwards [hn] with h hh β γ hβ hγ x hx y hy r t hrt P hp hB
  have hN (z : ↥neutral) (hz : z ∈ K) : ‖z‖ ≤ |M|+1 :=
    (hM z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hk := cross_bound (read_sa n) (Canonical.separate hA.2.1 hp hA.1.symm)
    (((clockU (atPlanck β h) ρ w r).norm_map x).trans_le (hN x hx))
    (((clockU (atPlanck γ h) ρ w t).norm_map y).trans_le (hN y hy))
    (hB.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) r.property t.property
    (hh β hβ x hx r).le (hh γ hγ y hy t).le
  apply (mul_lt_mul_iff_right₀ hd).mp
  refine (mul_le_mul_of_nonneg_right hrt (norm_nonneg _)).trans_lt ?_
  refine hk.trans_lt ?_
  change C * (δ * ε / 2 / C) < δ * ε
  rw [mul_div_cancel₀ _ hC.ne']
  exact half_lt_self (mul_pos hd he)

/-- Uniform asymptotic orthogonality itself is the identity test. -/
theorem orthogonal (hK : IsCompact K) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β γ : ScaleTT.Frame, Pair.Matched s β → Pair.Matched s γ →
      ∀ x ∈ K, ∀ y ∈ K, ∀ r t : Reading a, δ ≤ |r.val-t.val| →
      ‖⟪clockU (atPlanck β h) ρ w r x,clockU (atPlanck γ h) ρ w t y⟫_ℂ‖ < ε := by
  filter_upwards [local_cross ρ w hK ∅ ‖(1:End)‖ hd he] with h hh β γ hβ hγ x hx y hy r t hrt
  exact hh β γ hβ hγ x hx y hy r t hrt 1 (unit_supported _) le_rfl

#print axioms cross_bound
#print axioms local_cross
#print axioms orthogonal
end ADM.Quantum.Osgood.Quadratic.Pointer
