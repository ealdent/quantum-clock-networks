import TorusCanonicalEndpointAngle

/-! A deterministic band of n pairs of harmonically related sites. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

open AntiWick.Infinite (vacuum vacuum_unit)
variable {v : ↥neutral}

open Real (sinh cos sin exp)
open Pair.Escape (high high_injective)
open Action (transferA transferB alpha beta)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
variable {r k a δ : ℝ} {u : Atlas s c}

def first (n j : ℕ) := high (n+j)
def second (n j : ℕ) := high (2*(n+j)+1)

def band (n : ℕ) : Finset Site :=
  (Finset.range n).image (first n) ∪ (Finset.range n).image (second n)

theorem high_freq (n : ℕ) : siteFreq (high n) = (n:ℝ)+1 := by
  change Real.sqrt (∑ k : Fin 3, ((high n).1.val k : ℝ)^2) = _
  rw [Fin.sum_univ_three]
  simp [high,Real.sqrt_sq (by positivity : (0:ℝ) ≤ n + 1)]

theorem second_gain (s c : ℝ) (n j : ℕ) :
    gain s c (second n j) = 2 * gain s c (first n j) := by
  simp only [gain,first,second,high_freq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem vacates : Vacates band := by
  intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (siteFreq i))]
    with n hn hi
  rcases Finset.mem_union.mp hi with hi|hi <;>
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  · rw [first,high_freq,Nat.cast_add] at hn
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  rw [second,high_freq] at hn
  push_cast at hn
  linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) n]

theorem band_prod (n : ℕ) (f : Site → ℝ) :
    ∏ i ∈ band n, f i = ∏ j ∈ Finset.range n, f (first n j) * f (second n j) := by
  have hi : Function.Injective (first n) := fun _ _ he => Nat.add_left_cancel (high_injective he)
  have hj : Function.Injective (second n) := by
    intro j k he
    have hg := high_injective he
    omega
  have hd : Disjoint ((Finset.range n).image (first n)) ((Finset.range n).image (second n)) := by
    refine Finset.disjoint_left.mpr fun i h₁ h₂ => ?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h₂
    have h := high_injective hk
    have hb := Finset.mem_range.mp hj
    omega
  rw [band,Finset.prod_union hd,Finset.prod_image hi.injOn,Finset.prod_image hj.injOn,
    Finset.prod_mul_distrib]

def charge (s c r t : ℝ) (i : Site) := 1 + ‖transferB (gain s c i) r t‖^2

theorem charge_pair {j : ℕ} (hd : 0 < δ) (hr : |r| ≤ a) (ht : |t| ≤ a) (hgap : δ ≤ |t-r|)
    (h : exp a / margin δ ≤ |gain s c (first n j)|) :
    1 + margin δ ^ 2 ≤ charge s c r t (first n j) * charge s c r t (second n j) := by
  unfold charge
  rw [second_gain]
  rcases transfer_double hd hr ht hgap h with he|he
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
      (sq_nonneg _)))
    exact add_le_add_left (pow_le_pow_left₀ (margin_pos hd).le he 2) _
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right
    (sq_nonneg _)))
  exact add_le_add_left (pow_le_pow_left₀ (margin_pos hd).le he 2) _

theorem band_charge (s : ℝ) (hc : c ≠ 0) (a : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r t : ℝ, |r| ≤ a → |t| ≤ a → δ ≤ |t-r| →
      (1 + margin δ ^ 2)^n ≤ ∏ i ∈ band n, charge s c r t i := by
  have hp := abs_pos.mpr (Pair.scale_ne s hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (exp a / margin δ / |Pair.scale s c|))] with n hn r t hr ht hgap
  rw [band_prod,←Finset.card_range n,←Finset.prod_const,Finset.card_range]
  refine Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => charge_pair hd hr ht hgap ?_)
  change exp a / margin δ ≤ |Pair.scale s c * siteFreq (first n j)|
  rw [abs_mul,abs_of_pos (siteFreq_pos _),first,high_freq,Nat.cast_add]
  refine ((div_le_iff₀' hp).mp hn).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
  linarith [Nat.cast_nonneg (α:=ℝ) j]

#print axioms vacates
#print axioms band_charge

end ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
