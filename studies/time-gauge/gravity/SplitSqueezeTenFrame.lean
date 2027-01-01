import SplitSqueezeTenTop
import SplitMomentVariance

/-! # Exact vacuum comparison for the unit-amplitude frame on every grid -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


open Wave.Cube (siteScale)

def unitFrame (n : ℕ) : Family (Addr n Slot) Repeat.End :=
  stretch (fun _ => (siteScale (n+1))⁻¹) (Fock n)

theorem unitFrame_C (n : ℕ) : (Peak.F n).C = (unitFrame n).C := by
  have h : (siteScale (n+1) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold siteScale
    positivity
  funext a b
  change Grid.C 1 a b = (((siteScale (n+1))⁻¹:ℝ):ℂ) * (((siteScale (n+1))⁻¹:ℝ):ℂ) *
    Grid.C (siteScale (n+1)) a b
  rw [Complex.ofReal_inv, ← pow_two]
  rcases a with ⟨x,i,_|_⟩ <;> rcases b with ⟨y,k,_|_⟩ <;>
    by_cases e : x = y ∧ i = k <;> simp [Grid.C,e] <;> field_simp

theorem unitFrame_ordered (ls : List (List (Addr n Slot))) :
    Grid.gram 1 (Cloud.ordered (unitFrame n) ls 1) =
      Grid.gram 1 (Cloud.ordered (Peak.F n) ls 1) := by
  have hc (a b : Addr n Slot) : ‖(unitFrame n).C a b‖ ≤ 1 := by
    rw [← unitFrame_C]
    exact Cloud.contraction_bound _ _
  have hw (l : List (Addr n Slot)) :
      Grid.gram 1 ((unitFrame n).W l 1) = Grid.gram 1 ((Peak.F n).W l 1) := by
    cases l with
    | nil => simp
    | cons a l =>
      rw [unitFrame, stretch_word, LinearMap.smul_apply, Grid.gram_smul_right, Fock, W.system,
        Wave.Frame.vacuum, mul_zero, Peak.F, Cloud.vacuum_nonempty]
  have he := Cloud.ordered_compare (unitFrame n) (Peak.F n) (unitFrame_C n) hc
    (Cloud.test 1 1) (Cloud.test 1 1) ls.flatten.length ls.length 0 le_rfl (fun _ => True)
    (fun l _ _ => by rw [Cloud.test_apply, Cloud.test_apply, hw l, sub_self, norm_zero])
    ls le_rfl le_rfl (fun _ _ => trivial)
  rwa [mul_zero, norm_le_zero_iff, sub_eq_zero] at he

theorem unitFrame_pair (P Q : Chart n Slot) :
    Grid.gram 1 ((P.wick (unitFrame n) * Q.wick (unitFrame n)) 1) =
      Grid.gram 1 ((P.wick (Peak.F n) * Q.wick (Peak.F n)) 1) := by
  have ht (R : Chart n Slot) : R.On (fun _ => True) := fun _ _ _ => trivial
  have h := Moment.pair_compare (unitFrame n) (Peak.F n) (Cloud.test 1 1) (Cloud.test 1 1)
    (ht P) (ht Q) (fun _ => 1) (fun _ => 1) 0 (fun l m _ _ => by
      have he := unitFrame_ordered [l,m]
      simp only [Cloud.ordered_cons, Cloud.ordered_nil, mul_one] at he
      rw [Cloud.test_apply, Cloud.test_apply, he, sub_self, norm_zero, zero_mul, zero_mul])
  rwa [zero_mul, zero_mul, norm_le_zero_iff, sub_eq_zero] at h

theorem unitFrame_rescale {k : ℕ} {P : Chart n Slot} (h : P.On (fun l => l.length = k)) :
    P.wick (Fock n) = ((siteScale (n+1) : ℂ)^k) • P.wick (unitFrame n) := by
  have hz : (siteScale (n+1) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold siteScale
    positivity
  have hl (l : List (Addr n Slot)) :
      mono (fun _ => (siteScale (n+1))⁻¹) l = (siteScale (n+1))⁻¹ ^ l.length := by
    induction l with
    | nil => simp [mono]
    | cons a l ih => rw [mono_cons, ih, List.length_cons, pow_succ']
  have hw := stretch_wick (fun _ => (siteScale (n+1))⁻¹) (Fock n)
    (P := P) (a := (siteScale (n+1))⁻¹ ^ k)
    (h.mono fun l he => by rw [hl, he])
  rw [unitFrame, hw, Complex.ofReal_pow, Complex.ofReal_inv, smul_smul,
    ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_smul]

#print axioms unitFrame
#print axioms unitFrame_C
#print axioms unitFrame_ordered
#print axioms unitFrame_pair
#print axioms unitFrame_rescale

end ADM.Split.Squeeze
