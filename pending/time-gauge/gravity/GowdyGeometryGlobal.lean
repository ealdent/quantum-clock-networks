import GowdyGeometrySmooth

/-!
# Periodic vacuum metrics from polarized waves

For any C² field on t > 0, periodicity, the wave equation and zero
integrated momentum at one time are necessary and sufficient. The
metric reconstructed in this way is unique after fixing γ(s,0).
-/

noncomputable section
namespace ADM.Gowdy
set_option maxHeartbeats 700000

/-- The coefficients descend under the spatial deck transformation.
Dependence on the other two spatial coordinates is absent in this chart. -/
def Toroidal (φ γ : Field) : Prop := ∀ i j, Periodic (metric φ γ i j)

variable {φ γ : Field} {s : ℝ}

theorem toroidal_iff : Toroidal φ γ ↔ Periodic φ ∧ Periodic γ := by
  constructor
  · intro h
    have hf : Periodic φ := fun t ht x => Real.exp_injective (h 3 3 t ht x)
    refine ⟨hf, fun t ht x => ?_⟩
    have e : Real.exp (γ (t,x+2*Real.pi) - φ (t,x+2*Real.pi)) =
        Real.exp (γ (t,x) - φ (t,x)) := h 1 1 t ht x
    rw [hf t ht x] at e
    exact sub_left_inj.mp (Real.exp_injective e)
  · rintro ⟨hf,hg⟩ i j t ht x
    by_cases hij : i = j
    · subst j
      fin_cases i <;> simp [metric, diagonal, diagonalData, base, fiberY, fiberZ, hf t ht x, hg t ht x]
    · simp [metric, diagonal, hij]

theorem reconstruction (hφ : Smooth2 φ) (hw : Solves φ) (hs : 0 < s) (c : ℝ) :
    Smooth2 (reconstruct φ c s) ∧ Vacuum φ (reconstruct φ c s) ∧
      reconstruct φ c s (s,0) = c := by
  have h := reconstruct_potential hφ hw hs c
  have hg := h.smooth hφ
  exact ⟨hg, (vacuum_iff_C2 hφ hg).mpr (h.reduced hw), reconstruct_base φ c s⟩

theorem reconstruction_unique (hφ : Smooth2 φ) (hγ : Regular γ) (hv : Vacuum φ γ)
    (hs : 0 < s) (p : ℝ × ℝ) (hp : 0 < p.1) : γ p = reconstruct φ (γ (s,0)) s p :=
  (((vacuum_iff hφ.regular hγ).mp hv).potential hγ).eq_reconstruct hφ hs p hp

theorem exists_periodic_iff (hφ : Smooth2 φ) (hs : 0 < s) (c : ℝ) :
    (∃ γ, Smooth2 γ ∧ Vacuum φ γ ∧ Toroidal φ γ ∧ γ (s,0) = c) ↔
      Periodic φ ∧ Solves φ ∧ charge φ s = 0 := by
  constructor
  · rintro ⟨g,hg,hv,ht,_⟩
    obtain ⟨hf,hp⟩ := toroidal_iff.mp ht
    have h := (vacuum_iff_C2 hφ hg).mp hv
    exact ⟨hf, fun p hu => (h p hu).1, (periodic_iff_charge hφ.regular hg.regular h hf hs).mp hp⟩
  · rintro ⟨hf,hw,hq⟩
    obtain ⟨hg,hv,hc⟩ := reconstruction hφ hw hs c
    have h := (vacuum_iff_C2 hφ hg).mp hv
    exact ⟨_,hg,hv,toroidal_iff.mpr ⟨hf,(periodic_iff_charge hφ.regular hg.regular h hf hs).mpr hq⟩,hc⟩

#print axioms toroidal_iff
#print axioms reconstruction
#print axioms reconstruction_unique
#print axioms exists_periodic_iff

end ADM.Gowdy
