import GowdyOrbitClockDevice

/-! # Physical error bound uniform in the unknown areas and mode cutoff -/
noncomputable section
namespace ADM.Gowdy.OrbitClock
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Single Physical OrbitMeter
open OrbitPack (budget reserve reserve_pos)
open Set
open scoped InnerProductSpace
variable {K : Set Single.Point} {X Y : ℕ → ℝ} {r B C δ : ℝ}

def miss (d : Design K) (hK : IsCompact K) (W : Set (Single.Point × Single.Point))
    (X Y : ℕ → ℝ) (r : ℝ) (n : ℕ) (z : Single.Point) :=
  (measure d X Y r n).mass (out X Y r z) (d.code.bad hK z W n)

variable {W : Set (Single.Point × Single.Point)}

theorem risk_bound (d : Design K) (hK : IsCompact K) (hd : Forbidden K W) (B : ℝ) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ {X Y : ℕ → ℝ} {r δ : ℝ}, 1 ≤ r → 0 < δ →
      (∀ i ∈ d.sites, δ ≤ radius X Y i) → (∀ S, budget S X Y ≤ B) →
      ∀ z ∈ K, ∀ n : ℕ, 0 < n →
        miss d hK W X Y r n z ≤ U/n + V*n/(r*δ^2) := by
  obtain ⟨U,hU,hu⟩ := d.code.ideal_bound hK hd
  obtain ⟨V,hV,hv⟩ := local_bound d hK
  have hp := reserve_pos B
  refine ⟨2*U,2*V/reserve B,by positivity,by positivity,?_⟩
  intro X Y r δ hr hδ hradius hb z hz n hn
  refine (shots_bound (B:=device d X Y r) (trial_symm (OrbitMeter.tests d X Y r))
    (d.code.pred z) (unit X Y r z) n (d.code.bad hK z W n)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (hu z hz n hn) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hv hr hδ hradius hb z hz) (by positivity : (0:ℝ) ≤ 2*n))).trans ?_
  exact le_of_eq (by ring)

open Design (lengthFor length_bounds)

theorem rate (d : Design K) (hK : IsCompact K) (hd : Forbidden K W) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : ℕ → ℝ} {r δ : ℝ}, 1 ≤ r → 0 < δ → 1 ≤ r * δ^2 →
      (∀ i ∈ d.sites, δ ≤ radius X Y i) → (∀ S, budget S X Y ≤ B) →
      ∀ z ∈ K, miss d hK W X Y r (lengthFor (r*δ^2)) z ≤ C / Real.sqrt (r*δ^2) := by
  obtain ⟨U,V,hU,hV,h⟩ := risk_bound d hK hd B
  refine ⟨2*(U+V),by positivity,?_⟩
  intro X Y r δ hr hδ hl hradius hb z hz
  let l := r * δ^2
  obtain ⟨hn,hs,ht⟩ := length_bounds hl
  have hp : 0 < l := zero_lt_one.trans_le hl
  have hn' : 0 < (lengthFor l : ℝ) := by exact_mod_cast hn
  refine (h hr hδ hradius hb z hz _ hn).trans ?_
  have he : V*(lengthFor l:ℝ)/l ≤ V/lengthFor l := by
    rw [div_le_div_iff₀ hp hn',mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_left hs hV.le
  refine (add_le_add le_rfl he).trans ?_
  change U / (lengthFor l : ℝ) + V / lengthFor l ≤ 2*(U+V)/Real.sqrt l
  rw [←add_div,div_le_div_iff₀ hn' (Real.sqrt_pos.mpr hp),mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_left ht (add_pos hU hV).le]

#print axioms risk_bound
#print axioms rate

end ADM.Gowdy.OrbitClock
