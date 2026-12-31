import ModularTime.AreaDesign
import ModularTime.AreaGain

/-! A physical two-point construction. Each doublet has a common Gaussian
precision. First mask part of a change by gain, then by a squeeze, leaving a
small statistical residual. The proof includes zero budgets and zero counts. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset Pair

variable {x y a r s b d c w v E h : ℝ}

/-- e for an oscillator squeezed from precision s to precision z, with
unchanged shear. -/
def charge (s z : ℝ) := s/z + z/s - 2

/-- Squared affinity of the position densities on the two real members. -/
def fidelity (r z : ℝ) := 4*r*z/(r+z)^2

theorem fidelity_gap {r z : ℝ} (hr : 1 ≤ r) (hz : 1 ≤ z) :
    0 ≤ fidelity r z ∧ fidelity r z ≤ 1 ∧ 1 - fidelity r z ≤ (z-r)^2/4 := by
  have hr0 : 0 < r := by linarith
  have hz0 : 0 < z := by linarith
  have e : 1 - fidelity r z = (z-r)^2/(r+z)^2 := by
    unfold fidelity; field_simp; ring
  refine ⟨by unfold fidelity; positivity, sub_nonneg.mp ?_,?_⟩
  · rw [e]; positivity
  · rw [e]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
      (by nlinarith [show 2 ≤ r+z by linarith])

theorem charge_le {s z : ℝ} (hs : 1 ≤ s) (hz : 1 ≤ z) :
    0 ≤ charge s z ∧ charge s z ≤ (s-z)^2 := by
  have hs0 : 0 < s := by linarith
  have hz0 : 0 < z := by linarith
  have e : charge s z = (s-z)^2/(s*z) := by unfold charge; field_simp; ring
  rw [e]
  exact ⟨by positivity,div_le_self (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hs hz)⟩

/-- Choose one admissible gain g and one physical squeezed width z.
b is the excitation weight. w and v are the design weight and residual.
The construction applies also to a nonzero common WKB shear. -/
theorem adversary (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y-x ≤ c)
    (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d) (hE : b*d = E)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hs : d*w + v = max (c*h^2-a) 0) :
    ∃ g z : ℝ, 1 ≤ g ∧ g-1 ≤ a ∧ 1 ≤ z ∧ freq h x ≤ z/g ∧
      b * charge (freq h y) z ≤ E * (d*w^2) / 64 ∧
      1 - fidelity (freq h x) (z/g) ≤ v^2/256 := by
  let r := freq h x
  let s := freq h y
  have hr : 1 ≤ r := one h hx
  have hr0 : 0 < r := pos h hx
  have hs1 : 1 ≤ s := one h (hx.trans hxy)
  obtain ⟨hgap, hu⟩ := gap h hx hxy
  have hrs : r ≤ s := sub_nonneg.mp hgap
  have htop : s-r ≤ c*h^2/8 := hu.trans (by gcongr)
  let g := min (s/r) (1+a)
  let z := max (g*r) (s-d*w/8)
  have hg : 1 ≤ g := le_min ((one_le_div hr0).mpr hrs) (by linarith)
  have hg0 : 0 < g := by linarith
  have hga : g-1 ≤ a := by linarith [show g ≤ 1+a from min_le_right _ _]
  have hrz : r ≤ z/g := (le_div_iff₀ hg0).mpr (by rw [mul_comm]; exact le_max_left _ _)
  have hgr : g*r ≤ s := (le_div_iff₀ hr0).mp (min_le_left _ _)
  have hz : 1 ≤ z := (one_le_mul_of_one_le_of_one_le hg hr).trans (le_max_left _ _)
  have hzs : z ≤ s := max_le hgr (sub_le_self _ (by positivity))
  have hsz : s-z ≤ d*w/8 := by linarith [show s-d*w/8 ≤ z from le_max_right _ _]
  have hv' : z-g*r ≤ v/8 := by
    have hg' : s-g*r ≤ (d*w+v)/8 := by
      unfold g
      rcases le_total (s/r) (1+a) with hle | hle
      · rw [min_eq_left hle,div_mul_cancel₀ _ hr0.ne',sub_self]; positivity
      · rw [min_eq_right hle]
        have ub : c*h^2-a ≤ d*w+v := hs.ge.trans' (le_max_left _ _)
        nlinarith only [htop, ub, ha, mul_le_mul_of_nonneg_left hr ha]
    unfold z
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  have hv'' : z/g-r ≤ v/8 := by
    rw [div_sub' hg0.ne']
    exact (div_le_self (sub_nonneg.mpr (le_max_left _ _)) hg).trans hv'
  have nonneg₁ := sub_nonneg.mpr hzs
  have nonneg₂ := sub_nonneg.mpr hrz
  refine ⟨g,z,hg,hga,hz,hrz,?_,?_⟩
  · calc
      _ ≤ b * (s-z)^2 := mul_le_mul_of_nonneg_left (charge_le hs1 hz).2 hb.le
      _ ≤ b * (d*w/8)^2 := by gcongr
      _ = _ := by rw [← hE]; ring
  · calc
      _ ≤ (z/g-r)^2/4 := (fidelity_gap hr (hr.trans hrz)).2.2
      _ ≤ (v/8)^2/4 := by gcongr
      _ = _ := by ring

/-- A single pair of preparations works against *every* feasible allocation,
including choices made after seeing earlier readings. The last bound concerns
one block of data selected under the count caps. -/
theorem uniform_pair {ι : Type*} [Fintype ι] {m T : ℝ} {n a b d h : ι → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y-x ≤ c)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 ≤ d i)
    (hE : ∀ i, b i*d i = E) (hE0 : 0 ≤ E)
    (hn : n ∈ feasible m T)
    (hmax : IsMaxOn (value d (excess c (fun i => h i^2) a)) (feasible m T) n)
    (hval : value d (excess c (fun i => h i^2) a) n ≤ 1) :
    ∃ g z : ι → ℝ, (∀ i, 1 ≤ g i ∧ g i-1 ≤ a i ∧ 1 ≤ z i ∧ freq (h i) x ≤ z i/g i) ∧
      (∑ i, b i * charge (freq (h i) y) (z i)) ≤ E/64 ∧
      ∀ t ∈ feasible m T, (∑ i, t i * (1-fidelity (freq (h i) x) (z i/g i))) ≤ 1/256 := by
  let u := excess c (fun i => h i^2) a
  let w := weight d u n
  let v := residual d u n
  have hn0 (i : ι) : 0 ≤ n i := hn.1.1 i
  have hv (i : ι) : 0 ≤ v i :=
    div_nonneg (le_max_right _ _) (add_nonneg zero_le_one (mul_nonneg (hd i) (hn0 i)))
  have hw (i : ι) : 0 ≤ w i := mul_nonneg (hn0 i) (hv i)
  choose g z hg hz hz1 hgr hcost hf using
    (fun i => adversary (h:=h i) hx hxy hy (ha i) (hb i) (hd i) (hE i)
      (hw i) (hv i) (split hd hn u i))
  have hboth (t : ι → ℝ) (ht : t ∈ feasible m T) :
      (∑ i, d i*(w i)^2) + (∑ i, t i*(v i)^2) ≤ 1 :=
    (certificate hd hn hmax ht).trans hval
  refine ⟨g,z,fun i => ⟨hg i,hz i,hz1 i,hgr i⟩,?_,?_⟩
  · refine (sum_le_sum (fun i _ => hcost i)).trans ?_
    rw [← sum_div,← mul_sum]
    have hle : (∑ i, d i*(w i)^2) ≤ 1 := by
      have hnn := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hn0 i) (sq_nonneg (v i)))
      linarith only [hboth n hn, hnn]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hE0 hle) (by norm_num)
  · intro t ht
    refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i)
      (show 0 ≤ t i from ht.1.1 i))).trans ?_
    simp_rw [← mul_div_assoc,← sum_div]
    have hnn := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hd i) (sq_nonneg (w i)))
    exact div_le_div_of_nonneg_right (by linarith only [hboth t ht,hnn]) (by norm_num)

/-- Affinity tensors over selected doublets. -/
theorem product_loss {ι : Type*} (S : Finset ι) (F : ι → ℝ)
    (hF : ∀ i, F i ∈ Set.Icc (0:ℝ) 1) :
    1 - ∏ i ∈ S, F i ≤ ∑ i ∈ S, (1-F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hp : ∏ j ∈ S, F j ≤ 1 :=
      prod_le_one (fun j _ => (hF j).1) (fun j _ => (hF j).2)
    nlinarith only [ih,mul_nonneg (sub_nonneg.mpr (hF i).2) (sub_nonneg.mpr hp)]

end ModularTime.Gowdy.Design
