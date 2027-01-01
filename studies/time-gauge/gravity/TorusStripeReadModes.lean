import TorusStripeReadJet
import TorusAtlasProjectUnits

/-! # Exact support of the launch datum and its metric response -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}

open LatticeCharge (idx)
open LatticeAtlas (site coefficient envelope envelope_pos atom_pack)
open TensorForm (Index)

/-- Include both independently chosen polarizations of the stripe ray. -/
def stripeSites : Finset Site := Finset.univ.image fun i : Fin 2 => (Helix.ray,i)

private theorem retain_axis (S : Finset Site) :
    keep S Helix.anisotropy.2 = Helix.anisotropy.2 := map_zero _

private theorem retain_mode (hS : stripeSites ⊆ S) : keep S mode.2 = mode.2 := by
  have hv (i : Fin 2) : keep S (modeUnit (Helix.ray,i,1)).2 =
      (modeUnit (Helix.ray,i,1)).2 :=
    congrArg Prod.snd (lift_project_wave (S:=S) (i:=(Helix.ray,i))
      (hS (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)) 1)
  simp only [mode,Helix.polarized,Prod.snd_sum,Prod.smul_snd,map_sum,map_smul,hv]

theorem retain_data (hS : stripeSites ⊆ S) (s H p : ℝ) :
    cutoff S (data s H p) = data s H p := by
  rw [cutoff_apply]
  simp only [data,seed,Prod.snd_add,Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,map_zero,
    Prod.fst_add,Prod.smul_fst,map_smul,map_add,retain_axis,retain_mode hS]
  rfl

theorem retain_rate (hS : stripeSites ⊆ S) (p : ℝ) :
    keep S (rate p).2 = (rate p).2 := by
  simp only [rate,Prod.snd_add,Prod.smul_snd,map_add,map_smul,retain_axis,retain_mode hS]

def select (S : Finset Site) (A : Coord → ℝ) : Coord :=
  (∑ g, A (shearUnit g) • shearUnit g) +
  ∑ i ∈ S, ∑ k : Fin 2, A (TorusAtlas.wave i k) • TorusAtlas.wave i k

theorem select_shear (S : Finset Site) (A : Coord → ℝ) (g : Fin 5) :
    (select S A).1 g = A (shearUnit g) := by
  simp [select,Prod.fst_sum,shearUnit,TorusAtlas.wave,Finset.sum_apply,Pi.single_apply]

theorem select_wave (S : Finset Site) (A : Coord → ℝ) (l : Index) :
    (select S A).2 l = if site l ∈ S then A (modeUnit l) * (envelope l)⁻¹ else 0 := by
  have he (i : Site) (k : Fin 2) : l = idx i k ↔ site l = i ∧ l.2.2 = k := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; rfl
  have hs (i : Site) :
      (∑ k : Fin 2, A (TorusAtlas.wave i k) * tone i k l) =
        if site l = i then A (modeUnit l) * (envelope l)⁻¹ else 0 := by
    by_cases hi : site l = i
    · subst i
      simp [tone_apply,he,modeUnit,mul_ite,mode_index]
    · simp [tone_apply,he,hi]
  simp only [select,Prod.snd_add,Prod.snd_sum,Prod.smul_snd,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
  have hz (g : Fin 5) : (shearUnit g).2 l = 0 := rfl
  simp only [hz,mul_zero,Finset.sum_const_zero,zero_add,show ∀ i k,
    (TorusAtlas.wave i k).2 = tone i k from fun _ _ => rfl,hs]
  simp

theorem select_projection (S : Finset Site) (A : Coord → ℝ) (v : Coord)
    (h : ∀ q, avg (pair (frame q) (frame v)) = A q) :
    select S A = (v.1,keep S v.2) := by
  apply Prod.ext
  · funext g
    rw [select_shear,← h,Project.frame_shear,frame_hom]
  · ext i
    rw [select_wave,keep_apply]
    have he : A (modeUnit i) = coefficient v.2 i := by
      rw [← h,Project.frame_wave,← LatticeLift.field_pair,atom_pack,frame_read]
    rw [he,coefficient]
    have := (envelope_pos i).ne'
    split <;> [field_simp; rfl]

theorem selected_speed (hd : Ball s u.t (data s H p)) (hp : SmallWave p)
    (hS : stripeSites ⊆ S) : select S (u.velocity (data s H p)) = rate p := by
  obtain ⟨b⟩ := gauge_exists u
  rw [select_projection S _ (rate p) (fun q => by rw [← speed hd hp b,b.velocity hd]),
    retain_rate hS]

#print axioms retain_data
#print axioms selected_speed

end ADM.Quantum.TorusAtlas.Stripe
