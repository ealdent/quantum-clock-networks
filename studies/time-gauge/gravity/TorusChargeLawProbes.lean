import TorusChargeLawRead

/-! # Products of diagonal probes for joint occupation statistics -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
open Filter Set TorusSpace Sector
open LatticeCharge (Site)
open TorusAtlas.Clip.Defect
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {f g : (I → ℝ) → ℂ}

/-- A bounded diagonal multiplier of the omitted charge vector which asymptotically
commutes with every operator family regular in all three directions. -/
def Realized (g : (I → ℝ) → ℂ) : Prop :=
  ∃ (P : Finset Site × ℝ → End) (C : ℝ),
    (∀ q, ‖g q‖ ≤ C) ∧ (∀ p, ‖P p‖ ≤ C) ∧
    (∀ p (x : ↥neutral) μ, (P p x).val μ = g (tail p μ) * x.val μ) ∧
    ∀ U : ℝ → End, (∀ j, Regular j U) →
      Tendsto (fun p => ‖P p * U p.2 - U p.2 * P p‖) limitFilter (𝓝 0)

theorem Realized.const (z : ℂ) : Realized (fun _ => z) := by
  refine ⟨fun _ => z • (1 : End),‖z‖,fun _ => le_rfl,fun _ => ?_,fun _ _ _ => rfl,
    fun U _ => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    exact (norm_smul z x).le
  refine tendsto_const_nhds.congr fun p => ?_
  have he (X : End) : (z • (1 : End)) * X = X * (z • (1 : End)) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (map_smul X z x).symm
  rw [he,sub_self]
  exact (norm_zero (E:=End)).symm

theorem Realized.phase (j : I) (θ : ℝ) : Realized (fun q => exponential θ (q j)) :=
  ⟨fun p => probe p.1 j θ p.2,1,fun _ => (exponential_norm ..).le,
    fun _ => probe_norm ..,fun _ _ _ => probe_val ..,fun _ hu => (hu j).small θ⟩

theorem Realized.add (hf : Realized f) (hg : Realized g) :
    Realized (fun q => f q + g q) := by
  obtain ⟨P,C,hf,hP,hp,hPc⟩ := hf
  obtain ⟨Q,D,hg,hQ,hq,hQc⟩ := hg
  refine ⟨fun p => P p + Q p,C+D,fun q => (norm_add_le _ _).trans (add_le_add (hf q) (hg q)),
    fun p => (norm_add_le (P p) (Q p)).trans (add_le_add (hP p) (hQ p)),?_,fun U hu => ?_⟩
  · intro p x μ
    change (P p x).val μ + (Q p x).val μ = _
    rw [hp,hq,add_mul]
  have ht := (hPc U hu).add (hQc U hu)
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg (_ : End))
    (Eventually.of_forall fun p => ?_) ht
  rw [add_mul,mul_add,add_sub_add_comm]
  exact norm_add_le (_ : End) (_ : End)

theorem Realized.mul (hf : Realized f) (hg : Realized g) :
    Realized (fun q => f q * g q) := by
  obtain ⟨P,C,hf,hP,hp,hPc⟩ := hf
  obtain ⟨Q,D,hg,hQ,hq,hQc⟩ := hg
  have hc : 0 ≤ C := (norm_nonneg _).trans (hf 0)
  refine ⟨fun p => P p * Q p,C*D,
    fun q => (norm_mul_le _ _).trans (mul_le_mul (hf q) (hg q) (norm_nonneg _) hc),
    fun p => (norm_mul_le (P p) (Q p)).trans (mul_le_mul (hP p) (hQ p) (norm_nonneg (Q p)) hc),
    ?_,fun U hu => ?_⟩
  · intro p x μ
    rw [ContinuousLinearMap.mul_apply,hp,hq,mul_assoc]
  have ht := ((hPc U hu).mul_const D).add ((hQc U hu).const_mul C)
  rw [zero_mul,mul_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg (_ : End))
    (Eventually.of_forall fun p => ?_) ht
  have he (X Y Z : End) : X * Y * Z - Z * (X * Y) =
      (X * Z - Z * X) * Y + X * (Y * Z - Z * Y) := by
    simp only [sub_mul,mul_sub,mul_assoc]
    abel
  rw [he]
  exact (norm_add_le (_ : End) (_ : End)).trans (add_le_add
    ((norm_mul_le (_ : End) (_ : End)).trans (mul_le_mul_of_nonneg_left (hQ p) (norm_nonneg (_ : End))))
    ((norm_mul_le (_ : End) (_ : End)).trans (mul_le_mul_of_nonneg_right (hP p) (norm_nonneg (_ : End)))))

#print axioms Realized.const
#print axioms Realized.phase
#print axioms Realized.add
#print axioms Realized.mul

end ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
