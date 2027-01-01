import SliceFluxChoose
import TorusCanonicalTesting

/-! # Independent repeated trials with a detector error and a converse -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Osgood.Quadratic.Canonical.Trials

def coin (a : ℝ) (u : Bool) : ℝ := if u then a else 1-a

theorem coin_sum (a : ℝ) : ∑ u, coin a u = 1 := by simp [coin]

theorem coin_nonneg {a : ℝ} (h : a ∈ Icc (0:ℝ) 1) : ∀ u, 0 ≤ coin a u := by
  intro u
  cases u
  · exact sub_nonneg.mpr h.2
  exact h.1

theorem coin_dist (a b : ℝ) (u : Bool) : |coin a u - coin b u| = |a-b| := by
  cases u
  · change |1-a-(1-b)| = _
    rw [show 1-a-(1-b)=-(a-b) by ring,abs_neg]
  rfl

def defeat (a b : ℝ) {n : ℕ} (v : Record Bool n) :=
  |empirical v true - b| ≤ |empirical v true - a|

theorem cost_upper {a b t δ e : ℝ} {n : ℕ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : |t-a| ≤ δ) (hδ : δ < |a-b| / 2) (hn : 0 < n)
    (he : 0 < e) (hsize : Real.log (4/e) ≤ 2 * (n:ℝ) * (|a-b|/2 - δ)^2) :
    risk (coin t) (@defeat a b n) ≤ e := by
  refine hoeffding_size (coin_nonneg ht) (coin_sum _) hn (sub_pos.mpr hδ)
    (q:=coin a) (δ:=δ) (fun u => (coin_dist _ _ u).trans_le ha) ?_ he ?_
  · intro v hv hb
    have h := hv true
    rw [show coin a true = a from rfl] at h
    have hu := abs_sub_le a (empirical v true) b
    rw [abs_sub_comm a (empirical v true)] at hu
    unfold defeat at hb
    linarith only [h,hu,hb]
  · norm_num
    exact hsize

theorem cost_lower {a b e : ℝ} {n : ℕ} (ha : a ∈ Icc (1/16:ℝ) (15/16))
    (hb : b ∈ Icc (1/16:ℝ) (15/16)) (he : 0 < e) (hf : e ≤ 1/4)
    {A B : Record Bool n → Prop} (hsep : ∀ v, A v ∨ B v)
    (hA : risk (coin a) A ≤ e) (hB : risk (coin b) B ≤ e) :
    Real.log (1/e) ≤ 64 * n * |a-b|^2 := by
  have hv : ∀ u, 1/16 ≤ coin b u := by
    rintro (_|_) <;> simp only [coin,Bool.false_eq_true,↓reduceIte] <;> linarith [hb.1,hb.2]
  have hp : a ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hs := testing_decoder (coin_nonneg hp) (coin_sum a) (coin_sum b) (by norm_num) hv
    (fun u => (coin_dist _ _ u).le) hsep he (by linarith) hA hB
  rw [sq_abs]
  norm_num at hs
  linarith only [hs,confidence_factor he hf]
#print axioms coin_sum
#print axioms coin_nonneg
#print axioms coin_dist
#print axioms cost_upper
#print axioms cost_lower

end ADM.Slice.GraphFlux.ProperNormal
