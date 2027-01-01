import SplitFlatLocalCommutation

/-! # The linear commutation test for every displaced normal -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat
variable {n : ℕ}

private theorem cold_mul {s : Cell n} {u v : E} (h : Fits s cold u) (k : Fits s cold v) :
    Fits s cold (.mul u v) :=
  h.mul k fun _ _ hl hm a ha => (List.mem_append.mp ha).elim (hl a) (hm a)

/-- The curvature stencil uses coordinates alone, including on small
grids where several of its displaced letters can coincide. -/
theorem potential_cold (s : Cell n) : Fits s cold potential := by
  have hco (i j : I) : Fits s cold (cofE i j) :=
    (fit_cof s i j).mono fun _ h => h.q
  have hd : Fits s cold deltaE := (fit_delta s).mono fun _ h => h.q
  have hg (r : Radius) (k i j : I) : Fits s cold (gammaE r k i j) :=
    (fit_gamma s r k i j).mono fun _ h => h.q
  have hdg (a k i j : I) : Fits s cold (gammaDE a k i j) :=
    Fits.total fun l => cold_mul (hco k l)
      ((cold_mul hd ((fit_firstD s a l i j).mono fun _ h => h.q)).sub
        (Fits.total fun u => cold_mul ((fit_dq s r1 a l u).mono fun _ h => h.q) (hg r2 u i j)))
  have hr (i j : I) : Fits s cold (ricciE i j) :=
    Fits.total fun k => (((hdg k k i j).add
      (cold_mul (Fits.total fun l => hg r1 l k l) (hg r2 k i j))).sub
      (Fits.total fun l => cold_mul (hg r1 k i l) (hg r2 l k j))).sub (hdg i k j k)
  exact (Fits.zero _ _).sub (Fits.total fun i => Fits.total fun j => cold_mul (hco i j) (hr i j))

/-- Every expanded word either uses coordinates alone or stays on one site. -/
theorem normal_support (n : ℕ) (f : R) :
    (grid n (normal f)).On (fun l => cold l ∨ ∃ s, central s l) := by
  apply Block.On.scale
  apply Block.on_collect
  intro s _
  exact (((fit_kinetic s).mono fun _ h => Or.inr ⟨s,h⟩).add
    ((potential_cold s).mono fun _ h => Or.inl h)).coeff_left f

theorem smeared_induction (f : R) (z : Raw n) (d : ℝ) (x y : Cell n) (hxy : x ≠ y)
    (L : Repeat.End →ₗ[ℂ] ℂ)
    (hq : ∀ X, Repeat.act (test x) X = 0 → Repeat.act (test y) X = 0 → L X = 0)
    (hx : ∀ X, Repeat.act (test x) X = 0 → Repeat.act (minusP x) X = 0 → L X = 0)
    (hy : ∀ X, Repeat.act (test y) X = 0 → Repeat.act (minusP y) X = 0 → L X = 0) :
    L ((grid n (normal f)).wick (Semi.displaced (Fock n) z d)) = 0 := by
  rw [Block.wick,map_sum]
  apply sum_eq_zero
  intro i hi
  rw [map_smul,smul_eq_mul]
  by_cases hc : (grid n (normal f)).c i = 0
  · rw [hc,Complex.ofReal_zero,zero_mul]
  refine mul_eq_zero.mpr (Or.inr ?_)
  rcases normal_support n f i hi hc with h | ⟨s,hs⟩
  · exact hq _ (test_cold z d x h) (test_cold z d y h)
  by_cases he : s = x
  · have h : ∀ a ∈ (grid n (normal f)).w i, a.1 ≠ y := fun a ha =>
      by rw [hs a ha,he]; exact hxy
    exact hy _ (test_elsewhere z d y h) (minusP_elsewhere z d y h)
  have h : ∀ a ∈ (grid n (normal f)).w i, a.1 ≠ x := fun a ha => by rw [hs a ha]; exact he
  exact hx _ (test_elsewhere z d x h) (minusP_elsewhere z d x h)

theorem normal_induction (z : Raw n) (d : ℝ) (x y : Cell n) (hxy : x ≠ y)
    (L : Repeat.End →ₗ[ℂ] ℂ)
    (hq : ∀ X, Repeat.act (test x) X = 0 → Repeat.act (test y) X = 0 → L X = 0)
    (hx : ∀ X, Repeat.act (test x) X = 0 → Repeat.act (minusP x) X = 0 → L X = 0)
    (hy : ∀ X, Repeat.act (test y) X = 0 → Repeat.act (minusP y) X = 0 → L X = 0) :
    L ((grid n (normal 1)).wick (Semi.displaced (Fock n) z d)) = 0 :=
  smeared_induction 1 z d x y hxy L hq hx hy

#print axioms potential_cold
#print axioms normal_support
#print axioms smeared_induction
#print axioms normal_induction
end ADM.Split.FlatPair
