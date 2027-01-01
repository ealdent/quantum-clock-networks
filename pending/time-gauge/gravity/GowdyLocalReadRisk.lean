import GowdyLocalReadDevice

/-! # Uniform risk over the radius, observation area, phases and unseen modes -/
noncomputable section
namespace ADM.Gowdy.LocalRead
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Physical Weyl Set
open OrbitMeter (radius)
open OrbitPack (budget)
open OrbitClock (out)
open LocalCode (Design Setting Letter Separates rectangle)
open Single (Instrument trial dial trial_err mix mix_sq Tape shots shots_bound trial_symm err)
open Single.Design (lengthFor length_bounds)
open scoped InnerProductSpace
variable {K : Set Single.Point} {X Y : ℕ → ℝ} {r B C δ : ℝ}
variable {i : ℕ} {s : Time}

variable {F : Type*} [PseudoMetricSpace F] {f : Single.Point → F}

def fault (d : Design i s K) (hK : IsCompact K) (f : Single.Point → F)
    (δ : ℝ) (X Y : ℕ → ℝ) (r : ℝ) (n : ℕ) (z : Single.Point) :=
  (measure d r n).mass (out X Y r (s,z.2)) (d.code.bad hK z
    {p : Single.Point × Single.Point | δ ≤ dist (f p.1) (f p.2)} n)

theorem bound (d : Design i s K) (hK : IsCompact K) (B : ℝ)
    (hf : Continuous f) (hδ : 0 < δ) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ {X Y : ℕ → ℝ} {r : ℝ}, 1 ≤ r →
      (∀ S, budget S X Y ≤ B) → ∀ z ∈ K, radius X Y i = z.1.val →
      ∀ n : ℕ, 0 < n → fault d hK f δ X Y r n z ≤ U/n + V*n/r := by
  obtain ⟨U,hU,hu⟩ := d.report_bound hK hf hδ
  obtain ⟨V,hV,hv⟩ := disturbance d B hK
  refine ⟨2*U,2*V,by positivity,by positivity,?_⟩
  intro X Y r hr hb z hz hρ n hn
  refine (shots_bound (B:=device d r) (trial_symm (tests d r))
    (d.code.pred z) (OrbitClock.unit X Y r (s,z.2)) n
    (d.code.bad hK z {p : Single.Point × Single.Point | δ ≤ dist (f p.1) (f p.2)} n)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (hu z hz n hn) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hv hr hb z hz hρ) (by positivity : (0:ℝ) ≤ 2*n))).trans ?_
  exact le_of_eq (by ring)

theorem rate (d : Design i s K) (hK : IsCompact K) (B : ℝ)
    (hf : Continuous f) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : ℕ → ℝ} {r : ℝ}, 1 ≤ r →
      (∀ S, budget S X Y ≤ B) → ∀ z ∈ K, radius X Y i = z.1.val →
      fault d hK f δ X Y r (lengthFor r) z ≤ C / Real.sqrt r := by
  obtain ⟨U,V,hU,hV,h⟩ := bound d hK B hf hδ
  refine ⟨2*(U+V),by positivity,?_⟩
  intro X Y r hr hb z hz hρ
  obtain ⟨hn,hs,ht⟩ := length_bounds hr
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hn' : 0 < (lengthFor r : ℝ) := by exact_mod_cast hn
  refine (h hr hb z hz hρ _ hn).trans ?_
  have he : V*(lengthFor r:ℝ)/r ≤ V/lengthFor r := by
    rw [div_le_div_iff₀ hp hn',mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_left hs hV.le
  refine (add_le_add le_rfl he).trans ?_
  rw [←add_div,div_le_div_iff₀ hn' (Real.sqrt_pos.mpr hp),mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_left ht (add_pos hU hV).le]

#print axioms bound
#print axioms rate

end ADM.Gowdy.LocalRead
