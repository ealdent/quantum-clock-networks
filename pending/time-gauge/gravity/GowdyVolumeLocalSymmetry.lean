import GowdyVolumeLocalGreen

/-! # Symmetry without imposing any endpoint condition

The sum of the two terms in the product rule is globally integrable
by the local Green identity and the four Hilbert norms. The terms
are never integrated separately over the full line. -/

noncomputable section
namespace ADM.Gowdy.VolumeLocal
open Filter Set MeasureTheory History
open VolumeProp VolumeFlow VolumeTrace VolumeCurrent VolumeChart VolumeUnitary
open VolumeLocalClosed (HasLocal)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {A : Model E}
  (G : Factor A F)
  {X Y U V : Data G}

theorem by_parts (hXY : Local G X Y) (hUV : Local G U V)
    {u v : ℝ → E}
    (hu : u =ᵐ[volume] fun t => (X.val t).ofLp.1)
    (hv : v =ᵐ[volume] fun t => (U.val t).ofLp.1)
    (hd : ∀ a b, u b - u a = ∫ t in a..b, rate G t (X.val t) (Y.val t))
    (he : ∀ a b, v b - v a = ∫ t in a..b, rate G t (U.val t) (V.val t)) :
    Tendsto (fun t => ⟪u t,v t⟫_ℂ) atBot (𝓝 0) ∧
    Tendsto (fun t => ⟪u t,v t⟫_ℂ) atTop (𝓝 0) ∧
    ⟪X,V⟫_ℂ = ⟪Y,U⟫_ℂ := by
  have hi : Integrable (fun t => ⟪u t,v t⟫_ℂ) := by
    apply (L2.integrable_inner (𝕜 := ℂ) ((first E F).compLp X.val)
      ((first E F).compLp U.val)).congr
    filter_upwards [hu,hv,(first E F).coeFn_compLp X.val,
      (first E F).coeFn_compLp U.val] with t ht ht' h₁ h₂
    rw [ht,ht',h₁,h₂]
    rfl
  have hsum :
      (fun t => ⟪rate G t (X.val t) (Y.val t),v t⟫_ℂ +
         ⟪u t,rate G t (U.val t) (V.val t)⟫_ℂ) =ᵐ[volume]
      (fun t => Complex.I*(α : ℂ) *
        (⟪X.val t,V.val t⟫_ℂ - ⟪Y.val t,U.val t⟫_ℂ)) := by
    filter_upwards [hu,hv,hXY.1,hUV.1] with t ht ht' h₁ h₂
    rw [ht,ht']
    exact green G t _ _ _ _ h₁ h₂
  have h₁ := L2.integrable_inner (𝕜 := ℂ) X.val V.val
  have h₂ := L2.integrable_inner (𝕜 := ℂ) Y.val U.val
  obtain ⟨hb,ht,hg⟩ := VolumePrimitive.whole_increments hXY.2.1 hd hUV.2.1 he hi
    (((h₁.sub h₂).const_mul (Complex.I*(α : ℂ))).congr hsum.symm)
  refine ⟨hb,ht,?_⟩
  rw [integral_congr_ae hsum,integral_const_mul,integral_sub h₁ h₂,
    ← L2.inner_def,← L2.inner_def] at hg
  have hn : Complex.I * (α : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr α_pos.ne')
  exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hn)

variable {G}

theorem Local.symmetric (hXY : Local G X Y) (hUV : Local G U V) :
    ⟪X,V⟫_ℂ = ⟪Y,U⟫_ℂ := by
  obtain ⟨u,_,hu,hd⟩ := hXY.2.2
  obtain ⟨v,_,hv,he⟩ := hUV.2.2
  exact (by_parts G hXY hUV hu hv hd he).2.2

#print axioms by_parts
#print axioms Local.symmetric

end ADM.Gowdy.VolumeLocal
