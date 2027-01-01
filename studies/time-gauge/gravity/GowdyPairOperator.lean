import GowdyPairDensity

/-! # Tensor products of arbitrary one-mode unitaries -/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000


private theorem pair_exists (A B : Unitary) :
    ∃ T : Unitary₂, ∀ x y, T (ket₂ x y) = ket₂ (A x) (B y) := by
  let r (z : H × H) := (A z.1,B z.2)
  have hr : Function.Surjective r := by
    rintro ⟨x,y⟩
    exact ⟨(A.symm x,B.symm y),Prod.ext (A.apply_symm_apply _) (B.apply_symm_apply _)⟩
  have he (x y : H × H) : ⟪ket₂ x.1 x.2,ket₂ y.1 y.2⟫_ℂ =
      ⟪ket₂ (r x).1 (r x).2,ket₂ (r y).1 (r y).2⟫_ℂ := by
    simp only [inner_ket₂,r,LinearIsometryEquiv.inner_map_map]
  obtain ⟨T,hT⟩ := gram₂ ket₂_total (ket₂_total.reindex r hr) he
  exact ⟨T,fun x y => hT (x,y)⟩

def pair (A B : Unitary) : Unitary₂ := (pair_exists A B).choose

theorem pair_ket₂ (A B : Unitary) (x y : H) :
    pair A B (ket₂ x y) = ket₂ (A x) (B y) := (pair_exists A B).choose_spec _ _

theorem pair_overlap (A B : Unitary) :
    ⟪vacuum₂,pair A B vacuum₂⟫_ℂ = ⟪vacuum,A vacuum⟫_ℂ * ⟪vacuum,B vacuum⟫_ℂ := by
  rw [vacuum₂,pair_ket₂,inner_ket₂]

theorem pair_comp (A B C D : Unitary) (w : H₂) :
    pair A B (pair C D w) = pair (C.trans A) (D.trans B) w := by
  refine ket₂_total.ext (A := (pair C D).trans (pair A B))
    (B := pair (C.trans A) (D.trans B)) ?_ w
  rintro ⟨x,y⟩
  simp only [LinearIsometryEquiv.trans_apply,pair_ket₂]

theorem pair_inverse (A B : Unitary) : (pair A B).symm = pair A.symm B.symm := by
  apply LinearIsometryEquiv.ext
  apply ket₂_total.ext
  rintro ⟨x,y⟩
  apply (pair A B).injective
  simp only [pair_ket₂,LinearIsometryEquiv.apply_symm_apply]

theorem ket₂_induction (w : H₂) {P : H₂ → Prop} (hc : IsClosed {x | P x})
    (hk : ∀ x y, P (ket₂ x y)) (h₀ : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ c : ℂ, ∀ x, P x → P (c • x)) : P w :=
  ket₂_total.induction P hc h₀ ha hs (fun z => hk z.1 z.2) w

theorem pair_tendsto {ι : Type*} {l : Filter ι} {A B : ι → Unitary} {C D : Unitary}
    (ha : ∀ x, Tendsto (fun i => A i x) l (𝓝 (C x)))
    (hb : ∀ y, Tendsto (fun i => B i y) l (𝓝 (D y))) (w : H₂) :
    Tendsto (fun i => pair (A i) (B i) w) l (𝓝 (pair C D w)) := by
  refine ket₂_total.tendsto (fun i => pair (A i) (B i)) (pair C D) ?_ w
  rintro ⟨x,y⟩
  simp only [pair_ket₂]
  exact ket₂_tendsto (ha x) (hb y)

theorem pair_continuous {ι : Type*} [TopologicalSpace ι] {A B : ι → Unitary}
    (ha : ∀ x, Continuous (fun i => A i x))
    (hb : ∀ y, Continuous (fun i => B i y)) (w : H₂) :
    Continuous (fun i => pair (A i) (B i) w) := by
  apply continuous_iff_continuousAt.mpr
  intro i
  exact pair_tendsto (A := A) (B := B) (C := A i) (D := B i)
    (fun x => (ha x).tendsto i) (fun y => (hb y).tendsto i) w

#print axioms pair_ket₂
#print axioms pair_comp
#print axioms pair_inverse
#print axioms pair_tendsto
#print axioms pair_continuous
end ADM.Gowdy.Weyl
