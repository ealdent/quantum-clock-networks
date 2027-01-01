import TorusCanonicalWordBoxTransfer
/-! # Uniform strong convergence of a bounded family of field exponentials -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


open ADM.Slice (kick)
open ADM.Slice.Tidal.Fock (Core embed radiation)
open Fock.Bounded (Below)
open Fock.Pulse (mass coefficient coefficient_norm growth growth_nonneg growth_mono growth_sum
  cutoff_series cutoff_norm cutoff_exact power_norm U_series)

def boxIdeal (z : Box m) (r : ℝ) : Device :=
  Fock.Pulse.U (array z) (box_sum z) (box_zero z) r

private def radius (m : ℕ) := ∑' k, (m:ℝ)^2 * decay k ^ 2

private theorem radius_le (z : Box m) : mass (array z) ≤ radius m := by
  refine (box_sum z).tsum_le_tsum (fun k => ?_) (decay_square.mul_left _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (box_bound z k) _

private def tails (m k : ℕ) (p : ℕ × ℝ × Core × Box m) : Fock.Space :=
  coefficient (Complex.I * (p.2.1:ℂ)) k • (boxField p.1 p.2.2.2 ^ k) (embed p.2.2.1) -
  coefficient (Complex.I * (p.2.1:ℂ)) k •
    embed ((Fock.radiation (array p.2.2.2) (box_sum p.2.2.2) (box_zero p.2.2.2) ^ k) p.2.2.1)

private theorem tails_sum (N : ℕ) (t : ℝ) (x : Core) (z : Box m) :
    HasSum (fun k => tails m k (N,t,x,z))
      (kick t (boxField N z) (embed x) - boxIdeal z t (embed x)) :=
  (cutoff_series (box_sum z) (box_zero z) N t (embed x)).sub
    (U_series (box_sum z) (box_zero z) t x)

private theorem term_le (z : Box m) {x : Core} {t T R : ℝ} {k : ℕ} {v : Fock.Space}
    (ht : |t| ≤ T) (hR : ‖embed x‖ ≤ R)
    (hv : ‖v‖ ≤ growth (mass (array z)) n k * ‖embed x‖) :
    ‖coefficient (Complex.I * (t:ℂ)) k • v‖ ≤
      |T| ^ k / (k.factorial:ℝ) * growth (radius m) n k * |R| := by
  rw [norm_smul,coefficient_norm,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_assoc]
  refine mul_le_mul ?_ (hv.trans (mul_le_mul (growth_mono (radius_le z) n k)
    (hR.trans (le_abs_self R)) (norm_nonneg _) (growth_nonneg _ _ _)))
    (norm_nonneg _) (by positivity)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ht.trans (le_abs_self T)) _)
    (by positivity)

/-- Uniform in the entire Fourier box, including sources varying with Planck scale. -/
theorem sectors (m n : ℕ) (T R : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ T → ∀ x : Core, Below n x → ‖embed x‖ ≤ R →
      ∀ z : Box m, ‖kick t (boxField N z) (embed x) - boxIdeal z t (embed x)‖ < ε := by
  let S : Set (ℕ × ℝ × Core × Box m) :=
    {p | |p.2.1| ≤ T ∧ Below n p.2.2.1 ∧ ‖embed p.2.2.1‖ ≤ R}
  have hs := (growth_sum (radius m) n |T| (abs_nonneg _)).mul_right |R|
  have hu := tendstoUniformlyOn_tsum_nat (f := tails m) (s := S) (hs.add hs) (by
    rintro k ⟨N,t,x,z⟩ ⟨ht,hx,hR⟩
    exact (norm_sub_le _ _).trans (add_le_add
      (term_le z ht hR (cutoff_norm (box_sum z) (box_zero z) N hx k))
      (term_le z ht hR (power_norm (box_sum z) (box_zero z) hx k))))
  obtain ⟨L,hL⟩ := (_root_.Metric.tendstoUniformlyOn_iff.mp hu ε he).exists
  filter_upwards [eventually_ge_atTop (n+L)] with N hn t ht x hx hR z
  have hzero : ∑ k ∈ Finset.range L, tails m k (N,t,x,z) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkl := Finset.mem_range.mp hk
    simp only [tails,boxField,cutoff_exact (box_sum z) (box_zero z) hx k (N:=N) (by omega),sub_self]
  have hd := hL (N,t,x,z) ⟨ht,hx,hR⟩
  rwa [hzero,dist_zero_right,(tails_sum N t x z).tsum_eq] at hd

#print axioms sectors

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
