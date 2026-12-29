import GowdyGeometryFlat

/-!
# Exact periodic vacuum reduction and a criterion for genuine curvature

The hypotheses and conclusion are expressed in the fixed polarized
areal chart. The two Riemann components are evaluated in that chart.
A nonzero component implies that the tensor is nonzero.
-/

noncomputable section
namespace ADM.Gowdy
set_option maxHeartbeats 750000

def CurvedSlices (φ γ : Field) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ x : ℝ, Riem φ γ 2 3 2 3 (t,x) ≠ 0 ∨ Riem φ γ 3 1 3 1 (t,x) ≠ 0

variable {φ γ : Field} {s : ℝ}

theorem curved_iff_nonexceptional (hφ : Smooth2 φ) (hγ : Regular γ)
    (hv : Vacuum φ γ) (hf : Periodic φ) (hs : 0 < s) :
    CurvedSlices φ γ ↔ ¬ Exceptional φ s := by
  have h := (vacuum_iff hφ.regular hγ).mp hv
  constructor
  · intro hc he
    have hz := (he.special hφ hγ h hf hs).flat hφ.regular hγ
    obtain ⟨x,hx⟩ := hc s hs
    exact hx.elim (fun hk => hk (hz (s,x) hs 2 3 2 3)) (fun hk => hk (hz (s,x) hs 3 1 3 1))
  · intro hn t ht
    by_contra! hz
    have e := (slice_iff_flat hφ hγ hv hf ht).mp hz
    have d := (slice_iff_flat hφ hγ hv hf hs).mpr e
    exact hn (d.exceptional hφ.regular hγ h hf hs)

theorem curved_of_variation (hφ : Smooth2 φ) (hγ : Regular γ)
    (hv : Vacuum φ γ) (hf : Periodic φ) (hs : 0 < s) {x y : ℝ}
    (hxy : φ (s,x) ≠ φ (s,y) ∨ dt φ (s,x) ≠ dt φ (s,y)) : CurvedSlices φ γ := by
  rw [curved_iff_nonexceptional hφ hγ hv hf hs]
  rintro ⟨_,_,_,h⟩
  exact hxy.elim (fun hn => hn ((h x).1.trans (h y).1.symm))
    (fun hn => hn (mul_left_cancel₀ hs.ne' ((h x).2.trans (h y).2.symm)))

/-- Constructive in the reverse direction via the constraint integrals.
Fixing γ(s,0) picks out one field on the positive-time half-plane. -/
theorem exists_curved_iff (hφ : Smooth2 φ) (hs : 0 < s) (c : ℝ) :
    (∃ γ, Smooth2 γ ∧ Vacuum φ γ ∧ Toroidal φ γ ∧ γ (s,0) = c ∧ CurvedSlices φ γ) ↔
      Periodic φ ∧ Solves φ ∧ charge φ s = 0 ∧ ¬ Exceptional φ s := by
  constructor
  · rintro ⟨g,hg,hv,ht,hc,hk⟩
    obtain ⟨hf,hw,hq⟩ := (exists_periodic_iff hφ hs c).mp ⟨g,hg,hv,ht,hc⟩
    exact ⟨hf,hw,hq,(curved_iff_nonexceptional hφ hg.regular hv hf hs).mp hk⟩
  · rintro ⟨hf,hw,hq,he⟩
    obtain ⟨g,hg,hv,ht,hc⟩ := (exists_periodic_iff hφ hs c).mpr ⟨hf,hw,hq⟩
    exact ⟨g,hg,hv,ht,hc,(curved_iff_nonexceptional hφ hg.regular hv hf hs).mpr he⟩

/-- An explicit periodic vacuum with nonzero curvature at every point
and normalized orbit area as an everywhere timelike clock. -/
theorem curved_example :
    ∃ φ γ, Smooth2 φ ∧ Smooth2 γ ∧ Vacuum φ γ ∧ Toroidal φ γ ∧
      ∀ p : ℝ × ℝ, 0 < p.1 → 0 < Riem φ γ 2 3 2 3 p ∧ area φ γ p = p.1 ∧
        gradientNorm (inverse φ γ) (area φ γ) p < 0 := by
  let f := homogeneous 0 1
  let g := homogeneous 0 ((1:ℝ)^2/2)
  have hf : Smooth2 f := homogeneous_smooth _ _
  have hg : Smooth2 g := homogeneous_smooth _ _
  refine ⟨f,g,hf,hg,homogeneous_vacuum 0 1 0,toroidal_iff.mpr ⟨fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩,fun p hp => ⟨?_,area_eq _ _ p hp,area_timelike _ _ p hp⟩⟩
  rw [orbit_curvature hf.regular hg.regular p hp]
  have h : 2 * dt f p / p.1 - dt f p ^ 2 + dx f p ^ 2 = 1 / p.1 ^ 2 := by
    rw [homogeneous_t _ _ p hp, homogeneous_x]
    ring
  rw [h]
  have hz : 0 < ratioZ f g p := div_pos (fiberZ_pos _ _) (base_pos _ _ _)
  positivity

#print axioms curved_iff_nonexceptional
#print axioms curved_of_variation
#print axioms exists_curved_iff
#print axioms curved_example

end ADM.Gowdy
