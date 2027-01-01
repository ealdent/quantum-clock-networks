import SliceWeylNonlinearStrong

/-! # Uniformly separated nonlinear times on compact input families -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Nonlinear
open Filter Set
open ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.AntiWick.Infinite (End)
open ADM.Quantum.Osgood.Pair (run run_norm run_zero run_diff Matched strong timeMeter reader_sa
  reader_norm signal_size)
open ADM.Quantum.Osgood.Pair.Sample (Hilbert signal signal_gap)
open ADM.Quantum.Osgood.Pair.Central (matrix_bound)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
variable {s c a ε δ h r t : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {K L : Set Hilbert} {x y : Hilbert}

private theorem cross {A D : End} (hD : IsSelfAdjoint D) (hc : Commute D A)
    (ha : ‖A‖ ≤ 1) {p q M η : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (hx' : ‖D x - (p:ℂ) • x‖ < η) (hy' : ‖D y - (q:ℂ) • y‖ < η) :
    |p-q| * ‖⟪x,A y⟫_ℂ‖ ≤ 2 * M * η := by
  have hs : ⟪D x,A y⟫_ℂ = ⟪x,D (A y)⟫_ℂ := hD.isSymmetric _ _
  have he : D (A y) = A (D y) := DFunLike.congr_fun hc.eq y
  have hu : ((p-q:ℝ):ℂ) * ⟪x,A y⟫_ℂ =
      ⟪x,A (D y - (q:ℂ) • y)⟫_ℂ - ⟪D x - (p:ℂ) • x,A y⟫_ℂ := by
    rw [map_sub,map_smul,inner_sub_right,inner_smul_right,inner_sub_left,inner_smul_left,
      Complex.conj_ofReal,Complex.ofReal_sub,hs,he]
    ring
  have hc' (u v : Hilbert) : ‖⟪u,A v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ :=
    (matrix_bound A u v).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) ha) (norm_nonneg _))
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,hu]
  refine (norm_sub_le _ _).trans ((add_le_add (hc' _ _) (hc' _ _)).trans ?_)
  refine (add_le_add
    (mul_le_mul hx hy'.le (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul hx'.le hy (norm_nonneg _) ((norm_nonneg _).trans hx'.le))).trans_eq ?_
  ring

/-- The two states may be chosen from arbitrary compact families. The correction
can depend on every parameter, provided it commutes with the actual reader. -/
theorem separated (w : Window u a) (ρ : TorusQuantum.Width) (hK : IsCompact K)
    (hL : IsCompact L) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ γ : ScaleTT.Frame, Matched s γ → ∀ r t : ℝ, |r| ≤ a → |t| ≤ a → δ ≤ |r-t| →
      ∀ x ∈ K, ∀ y ∈ L, ∀ A : End, ‖A‖ ≤ 1 → Commute (timeMeter h) A →
        ‖⟪run β ρ w x h r,A (run γ ρ w y h t)⟫_ℂ‖ < ε := by
  have hc := hK.union hL
  obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
  let M := max B 1
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz := Real.cosh_pos a
  let q := δ / Real.cosh a ^ 2
  have hq : 0 < q := by unfold q; positivity
  let η := q*ε/(4*M)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [strong_compact w ρ hc hη] with h hh β hβ γ hγ r t hr ht hrt x hx y hy A hA heq
  have h₁ : q ≤ |signal r - signal t| :=
    (div_le_iff₀' (sq_pos_of_pos hz)).mpr (hrt.trans (signal_gap hr ht))
  have hx' : x ∈ K ∪ L := Or.inl hx
  have hy' : y ∈ K ∪ L := Or.inr hy
  have h₂ := cross (D:=timeMeter h) (reader_sa _) heq hA
    (show ‖run β ρ w x h r‖ ≤ M by rw [run_norm]; exact (hB x hx').trans (le_max_left _ _))
    (show ‖run γ ρ w y h t‖ ≤ M by rw [run_norm]; exact (hB y hy').trans (le_max_left _ _))
    (hh β hβ r hr x hx') (hh γ hγ t ht y hy')
  apply (mul_lt_mul_iff_right₀ hq).mp
  refine ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans h₂).trans_lt ?_
  rw [show 2*M*η = q*ε/2 by unfold η; field_simp; ring]
  exact half_lt_self (mul_pos hq he)

theorem compact_cross (w : Window u a) (ρ : TorusQuantum.Width) (hK : IsCompact K)
    (hL : IsCompact L) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x ∈ K, ∀ y ∈ L,
      ∀ A : End, ‖A‖ ≤ 1 → Commute (timeMeter h) A →
        ‖⟪run β ρ w x h t,A y⟫_ℂ‖ < ε := by
  filter_upwards [separated w ρ hK hL hd he] with h hh β hm t ht ha x hx y hy A hA hc
  simpa only [run_zero] using hh β hm β hm t 0 ha (by rw [abs_zero]; exact w.pos.le)
    (by simpa only [sub_zero] using ht) x hx y hy A hA hc

theorem compact_weak (w : Window u a) (ρ : TorusQuantum.Width) (hK : IsCompact K)
    (hL : IsCompact L) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x ∈ K, ∀ y ∈ L,
        ‖⟪y,run β ρ w x h t⟫_ℂ‖ < ε := by
  filter_upwards [compact_cross w ρ hK hL hd he] with h hh β hm t ht ha x hx y hy
  rw [norm_inner_symm]
  exact hh β hm t ht ha x hx y hy 1 (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by rw [ContinuousLinearMap.one_apply,one_mul]) (Commute.one_right _)

#print axioms separated
#print axioms compact_cross
#print axioms compact_weak
end ADM.Slice.Tidal.Fock.Nonlinear
