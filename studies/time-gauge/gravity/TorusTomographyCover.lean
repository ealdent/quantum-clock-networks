import TorusTomographyDense

/-! # A finite family with a global linear separation bound -/
noncomputable section
namespace ADM.Quantum.TorusTomography
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open TorusRead (read)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

variable {D : Submodule ℂ E} (A : Path E) (κ s : ℝ) {I : Set ℝ}

/-- The preparations, detectors and origin s are shared by all pairs of times. -/
def Resolves (I : Set ℝ) (P : Finset (Probe D)) (δ : ℝ) : Prop :=
  ∀ r ∈ I, ∀ t ∈ I, ∃ w ∈ P,
    δ * |r-t| ≤ |read A κ s w.p w.x r - read A κ s w.p w.x t|

private theorem local_pair (hD : Dense (D : Set E)) (hk : κ ≠ 0)
    (ha : Active A I) (hn : NoReturn A κ I) (z : ↥(I ×ˢ I)) :
    ∃ w : Probe D, ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ y : ℝ × ℝ in 𝓝 z.val, δ * |y.1-y.2| ≤
        |read A κ s w.p w.x y.1 - read A κ s w.p w.x y.2| := by
  obtain ⟨⟨r,t⟩,hr,ht⟩ := z
  by_cases h : r = t
  · subst t
    obtain ⟨w,hw⟩ := diagonal_probe A κ s hD hk ha hr
    let f := read A κ s w.p w.x
    change deriv f r ≠ 0 at hw
    have he : ∀ᶠ t in 𝓝 r, |deriv f t - deriv f r| < |deriv f r|/2 :=
      (TorusRead.deriv_continuous A κ s w.p w.x).continuousAt
        (Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr hw)))
    obtain ⟨a,ha',hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
    rw [Real.closedBall_eq_Icc] at hs
    have hR : TorusRead.Ramp f r a (deriv f r) :=
      ⟨ha',hw,fun t => (TorusRead.read_derivative _ _ _ t _ _).differentiableAt,
       fun _ h => hs h⟩
    have hx : ∀ᶠ u in 𝓝 r, u ∈ TorusRead.window r a :=
      Icc_mem_nhds (sub_lt_self _ ha') (lt_add_of_pos_right _ ha')
    refine ⟨w,_,half_pos (abs_pos.mpr hw),?_⟩
    rw [nhds_prod_eq]
    filter_upwards [hx.prod_mk hx] with y hy
    exact hR.separation _ hy.1 _ hy.2
  obtain ⟨w,hw⟩ := separated_probe A κ s hD hn hr ht h
  let f := read A κ s w.p w.x
  let δ := |f r-f t| / (2 * |r-t|)
  have hp : 0 < |f r-f t| := abs_pos.mpr (sub_ne_zero.mpr hw)
  have hd : 0 < |r-t| := abs_pos.mpr (sub_ne_zero.mpr h)
  refine ⟨w,δ,div_pos hp (mul_pos zero_lt_two hd),?_⟩
  have hc : Continuous f := TorusRead.read_continuous _ _ _ _ _
  have ho : IsOpen {y : ℝ × ℝ | δ * |y.1-y.2| < |f y.1 - f y.2|} :=
    isOpen_lt (continuous_const.mul (continuous_fst.sub continuous_snd).abs)
      ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs
  have hm : δ * |r-t| < |f r-f t| := by
    calc
      _ = |f r-f t| / 2 := by unfold δ; field_simp
      _ < _ := half_lt_self hp
  filter_upwards [ho.mem_nhds (x:=(r,t)) hm] with y hy
  exact le_of_lt hy

theorem finite_lock (hD : Dense (D : Set E)) (hI : IsCompact I) (hs : s ∈ I)
    (hk : κ ≠ 0) (ha : Active A I) (hn : NoReturn A κ I) :
    ∃ P : Finset (Probe D), ∃ δ > 0, Resolves A κ s I P δ := by
  classical
  choose w d hd hw using local_pair A κ s hD hk ha hn
  let U (y : ℝ × ℝ) (hy : y ∈ I ×ˢ I) : Set (ℝ × ℝ) :=
    {z | d ⟨y,hy⟩ * |z.1-z.2| ≤
      |read A κ s (w ⟨y,hy⟩).p (w ⟨y,hy⟩).x z.1 - read A κ s (w ⟨y,hy⟩).p (w ⟨y,hy⟩).x z.2|}
  obtain ⟨S,hS⟩ := (hI.prod hI).elim_nhds_subcover' U fun z hz => hw ⟨z,hz⟩
  obtain ⟨v,hv,_⟩ := mem_iUnion₂.mp (hS (show (s,s) ∈ I ×ˢ I from ⟨hs,hs⟩))
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image S d ⟨v,hv⟩
  refine ⟨S.image w,d j,hd j,?_⟩
  intro r hr t ht
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hS (show (r,t) ∈ I ×ˢ I from ⟨hr,ht⟩))
  exact ⟨w y,Finset.mem_image_of_mem _ hy,
    (mul_le_mul_of_nonneg_right (hj y hy) (abs_nonneg _)).trans he⟩

#print axioms finite_lock

end ADM.Quantum.TorusTomography
