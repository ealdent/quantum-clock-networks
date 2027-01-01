import SplitGNSSum
import SplitGNSStrong

/-! # The minimal strongly continuous Gaussian dilation

The span of translates of the initial Hilbert space is dense. The
translation representation is faithful, and strong convergence to a
translation is equivalent to vanishing variance of the lapse difference. -/
noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- Minimality with the initial lapse fixed at zero. -/
theorem orbit_dense :
    Dense (↑(Submodule.span ℂ {z : K | ∃ f x, T f (η 0 x) = z}) : Set K) := by
  simpa only [T_η,add_zero] using dense

theorem T_commute (h g : R) (z : K) : T h (T g z) = T g (T h z) := by
  rw [←T_add,←T_add,add_comm]

private theorem vacuum_ne_zero : embed 1 ≠ 0 := by
  intro hv
  have hp := SplitWick.Grid.gram_pos (one_ne_zero : (1 : Moment.CellPoly) ≠ 0)
  rw [←realizes.inner,hv,inner_zero_left,Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- One nonzero fixed input suffices to recover the variance from displacements. -/
theorem variance_of_strong {ι : Type*} {l : Filter ι} {u : ι → R} {h f : R}
    {x : Space} (hx : x ≠ 0)
    (hs : Tendsto (fun i => T (u i) (η f x)) l (𝓝 (T h (η f x)))) :
    Tendsto (fun i => variance (u i - h)) l (𝓝 0) := by
  have hd := (tendsto_iff_norm_sub_tendsto_zero.mp hs).pow 2
  simp only [displacement,zero_pow (by decide : 2 ≠ 0)] at hd
  have he : Tendsto (fun i => Real.exp (-variance (u i - h) / 2)) l (𝓝 1) := by
    have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
    have hg := ((hd.div_const (‖x‖ ^ 2)).div_const 2).const_sub 1
    rw [zero_div,zero_div,sub_zero] at hg
    refine hg.congr' (Eventually.of_forall fun i => ?_)
    rw [mul_div_cancel_right₀ _ hn,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      sub_sub_cancel]
  have hv := (he.log one_ne_zero).mul_const (-2)
  rw [Real.log_one,zero_mul] at hv
  refine hv.congr' (Eventually.of_forall fun i => ?_)
  rw [Real.log_exp]
  ring

theorem strong_iff {ι : Type*} {l : Filter ι} {u : ι → R} {h : R} :
    (∀ z : K, Tendsto (fun i => T (u i) z) l (𝓝 (T h z))) ↔
      Tendsto (fun i => variance (u i - h)) l (𝓝 0) :=
  ⟨fun hs => variance_of_strong vacuum_ne_zero (hs (η 0 (embed 1))),strong_of_variance⟩

theorem T_injective : Function.Injective T := by
  intro g h he
  have ht : Tendsto (fun _ : ℕ => variance (g-h)) atTop (𝓝 0) := by
    apply (strong_iff (u:=fun _ : ℕ => g) (h:=h) (l:=atTop)).mp
    intro z
    rw [he]
    exact tendsto_const_nhds
  by_contra hn
  have hc : variance (g-h) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  exact (Moment.variance_pos (sub_ne_zero.mpr hn)).ne' hc

#print axioms orbit_dense
#print axioms T_commute
#print axioms variance_of_strong
#print axioms strong_iff
#print axioms T_injective
end ADM.Split.Finite.GNS
