import TorusCanonicalSwitchSignal
import TorusQuadraticTestStates
/-! # A gravitational pivot for a continuous unitary completion -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
open Pair.Sample (ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
variable {s c a t r h δ ε : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {ρ : TorusQuantum.Width} {w : Window u a}
  {b p x y : ↥neutral}

open AntiWick.Infinite.Quadrature.Scale
open Pair (Matched)

private theorem late_small (x : ↥neutral) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖⟪atom 0 n,x⟫_ℂ‖ < ε := by
  have ho : Orthonormal ℂ (atom 0) := ⟨atom_unit 0,fun _ _ e => orthogonal 0 e⟩
  filter_upwards [((ho.inner_products_summable x).tendsto_atTop_zero).eventually_lt_const
    (sq_pos_of_pos he)] with n h
  exact lt_of_not_ge (fun hn => h.not_ge (pow_le_pow_left₀ he.le hn 2))

theorem orbit_continuous (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (h : ℝ) : Continuous (Pair.state β ρ w h) := by
  let K := TorusAtlas.Clip.continuum (atPlanck β h) ρ w
  have hh := K.U_continuous (TorusAtlas.Clip.rate (atPlanck β h) c) s
  exact (hh.comp (continuous_const.add continuous_id)).clm_apply continuous_const

private theorem pivot_exists (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (h : ℝ) : ∃ n : ℕ, 2 ≤ n ∧ h⁻¹ ≤ (n:ℝ) ∧
      ∀ t : ℝ, |t| ≤ a → ‖⟪atom 0 n,Pair.state β ρ w h t⟫_ℂ‖ ≤ 1/2 := by
  have hc := isCompact_Icc (a:= -a) (b:=a) |>.image (orbit_continuous β ρ w h)
  obtain ⟨S,_,hs,hcov⟩ := hc.finite_cover_balls (by norm_num : (0:ℝ)<1/4)
  have hS : ∀ᶠ n : ℕ in atTop, ∀ y ∈ S, ‖⟪atom 0 n,y⟫_ℂ‖ < 1/4 :=
    (eventually_all_finite hs).mpr fun y _ => late_small y (by norm_num)
  obtain ⟨n,hn,hn',hsmall⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (h⁻¹))).and hS)).exists
  refine ⟨n,hn,hn',fun t ht => ?_⟩
  obtain ⟨y,hy,hb⟩ := Set.mem_iUnion₂.mp (hcov ⟨t,abs_le.mp ht,rfl⟩)
  rw [Metric.mem_ball,dist_eq_norm] at hb
  have hB := norm_inner_le_norm (𝕜:=ℂ) (atom 0 n) (Pair.state β ρ w h t - y)
  rw [inner_sub_right,atom_unit,one_mul] at hB
  exact le_trans (norm_sub_norm_le _ _ |>.trans hB |>.trans hb.le |>
    sub_le_iff_le_add.mp) (by linarith only [hsmall y hy])

/-- A neutral pure shear occupation chosen once for the entire scale window.
No additional Hilbert space is attached. -/
def index (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) :=
  (pivot_exists β ρ w h).choose

def pivot (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) :=
  atom 0 (index β ρ w h)

theorem pivot_unit (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) :
    ‖pivot β ρ w h‖ = 1 := atom_unit _ _

theorem pivot_orthogonal (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : ℝ) : ⟪pivot β ρ w h,vacuum⟫_ℂ = 0 :=
  orthogonal 0 (k:=0) (show index β ρ w h ≠ 0 from
    (lt_of_lt_of_le (by norm_num : 0 < 2) (pivot_exists β ρ w h).choose_spec.1).ne')

theorem pivot_overlap (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : ℝ) (ht : |t| ≤ a) : ‖⟪Pair.state β ρ w h t,pivot β ρ w h⟫_ℂ‖ ≤ 1/2 := by
  rw [norm_inner_symm]
  exact (pivot_exists β ρ w h).choose_spec.2.2 t ht

theorem pivot_small (w : Window u a) (ρ : TorusQuantum.Width) (x : ↥neutral)
    (he : 0 < ε) : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β, ‖⟪pivot β ρ w h,x⟫_ℂ‖ < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (late_small x he)
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (N:ℝ))]
    with h hh β
  have hn : (N:ℝ) ≤ (index β ρ w h:ℝ) := hh.trans (pivot_exists β ρ w h).choose_spec.2.1
  exact hN _ (by exact_mod_cast hn : N ≤ index β ρ w h)

#print axioms orbit_continuous
#print axioms pivot_unit
#print axioms pivot_orthogonal
#print axioms pivot_overlap
#print axioms pivot_small

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
