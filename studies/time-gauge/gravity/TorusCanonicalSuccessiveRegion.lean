import TorusCanonicalSuccessiveWindow
import TorusCanonicalSuccessivePrior
/-! # Strictly ordered display windows and a failure of factorization -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

open scoped Classical
variable {r t : Reading a} {l v : ℝ} {x : Fock.Space}

/-- A joint table cannot be a product if this signed minor is positive. -/
def minor (f : Fin 2 → Fin 2 → ℝ) := f 0 0 * f 1 1 - f 0 1 * f 1 0

theorem no_product {f : Fin 2 → Fin 2 → ℝ} (hm : 0 < minor f) :
    ¬ ∃ p q : Fin 2 → ℝ, ∀ i j, f i j = p i * q j := by
  rintro ⟨p,q,h⟩
  apply hm.ne'
  unfold minor
  simp_rw [h]
  ring

structure Bounds (f : Fin 2 → Fin 2 → ℝ) : Prop where
  left : 1/8 ≤ f 0 0
  right : 1/8 ≤ f 1 1
  upper : |f 0 1| ≤ 1/64
  lower : |f 1 0| ≤ 1/64

theorem Linked.bounds (H : Linked (law q d y s c r t l v x)) :
    Bounds (law q d y s c r t l v x) := by
  refine ⟨H.left.le,H.right.le,?_,?_⟩
  · rw [abs_of_nonneg (show 0 ≤ law q d y s c r t l v x 0 1 from sq_nonneg _)]
    exact H.upper.le
  rw [abs_of_nonneg (show 0 ≤ law q d y s c r t l v x 1 0 from sq_nonneg _)]
  exact H.lower.le

theorem Bounds.robust {f g : Fin 2 → Fin 2 → ℝ} (H : Bounds f)
    (h : ∀ i j, |g i j - f i j| ≤ 1/64) : 1/512 < minor g := by
  have h₁ : 1/16 < g 0 0 := by linarith only [H.left,(abs_le.mp (h 0 0)).1]
  have h₂ : 1/16 < g 1 1 := by linarith only [H.right,(abs_le.mp (h 1 1)).1]
  have h₃ : |g 0 1| ≤ 1/32 := by
    linarith only [H.upper,h 0 1,abs_sub_abs_le_abs_sub (g 0 1) (f 0 1)]
  have h₄ : |g 1 0| ≤ 1/32 := by
    linarith only [H.lower,h 1 0,abs_sub_abs_le_abs_sub (g 1 0) (f 1 0)]
  have hm : (1/16:ℝ) * (1/16) < g 0 0 * g 1 1 := by gcongr
  have hu := mul_le_mul h₃ h₄ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hu
  unfold minor
  linarith only [hm,(le_abs_self _).trans hu]

theorem singleton (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r t : Reading a)
    (l v : ℝ) (x : Fock.Space) (i j : Fin 2) :
    flags q d y s c r t l v x {(i,j)} = law q d y s c r t l v x i j := by
  fin_cases i <;> fin_cases j <;> simp [flags,Fin.sum_univ_two]

/-- We choose two separated open bins strictly before t and strictly after 0.
All pairs in their product are in forward order, with a positive gap. -/
theorem Setting.windows {z : Fock.Space} (H : Setting L q d y r t l v K z) :
    ∃ a₀ a₁ b₀ b₁ : ℝ, 0 < a₀ ∧ a₀ < a₁ ∧ a₁ < b₀ ∧ b₀ < b₁ ∧ b₁ < t.val ∧
      ∀ r' t' : Reading a, r'.val ∈ Ioo a₀ a₁ → t'.val ∈ Ioo b₀ b₁ →
        Linked (law q d y s c r' t' v v z) := by
  obtain ⟨e,he,hb⟩ := _root_.Metric.eventually_nhds_iff.mp (linked_near H.links)
  let k := min e t.val / 5
  have hk : 0 < k := div_pos (lt_min he H.later) (by norm_num)
  have hek : 5*k ≤ e := by unfold k; linarith only [min_le_left e t.val]
  have htk : 5*k ≤ t.val := by unfold k; linarith only [min_le_right e t.val]
  refine ⟨t.val-4*k,t.val-3*k,t.val-2*k,t.val-k,by linarith,by linarith,
    by linarith,by linarith,by linarith,?_⟩
  intro r' t' hr ht
  apply hb (y:=(r',t'))
  rw [Prod.dist_eq,Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
  change |r'.val-t.val| < e ∧ |t'.val-t.val| < e
  rw [abs_lt,abs_lt]
  exact ⟨⟨by linarith [hr.1],by linarith [hr.2]⟩,by linarith [ht.1],by linarith [ht.2]⟩

#print axioms no_product
#print axioms Linked.bounds
#print axioms Bounds.robust
#print axioms singleton
#print axioms Setting.windows

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
