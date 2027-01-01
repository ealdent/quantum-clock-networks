import TorusShellProduct

/-! # Raw standing quadratures as exact disks in the positive circular mode -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


def posMode : Site ↪ AllMode where
  toFun i := .inr (i,true)
  inj' _ _ h := (Prod.mk.inj (Sum.inr.inj h)).1

def gain (i : Site) : ℝ := max (b.width i) (b.width i)⁻¹

theorem gain_one (i : Site) : 1 ≤ gain b i := by
  rcases le_total 1 (b.width i) with h|h
  · exact le_max_of_le_left h
  exact le_max_of_le_right ((one_le_inv₀ (b.pos i)).mpr h)

theorem gain_pos (i : Site) : 0 < gain b i := lt_of_lt_of_le zero_lt_one (gain_one b i)

theorem gain_eq (i : Site) : gain b i = if 1 ≤ b.width i then b.width i else (b.width i)⁻¹ := by
  split
  · rename_i h
    exact max_eq_left ((inv_le_one_of_one_le₀ h).trans h)
  · rename_i h
    exact max_eq_right ((le_of_not_ge h).trans ((one_le_inv₀ (b.pos i)).mpr (le_of_not_ge h)))

/-- For each pair use the more amplified of the two real standing blocks.
Both coordinates are normalized by the lattice envelope in Clip.rawQ and Clip.rawP. -/
def selected (z : Labels) (i : Site) : Plane :=
  if 1 ≤ b.width i then (rawP b ρ 1 z).2 i else (rawQ b ρ 1 z).2 i

def other (i : Site) (y : Labels) : ℂ :=
  if 1 ≤ b.width i then conj (y (.inr (i,false))) else -conj (y (.inr (i,false)))

def orient (i : Site) (d : Plane) : ℂ :=
  if 1 ≤ b.width i then -(d 1:ℂ) + (d 0:ℂ) * Complex.I
  else (d 0:ℂ) + (d 1:ℂ) * Complex.I

theorem orient_sq (i : Site) (d : Plane) : ‖orient b i d‖^2 = sqLength d := by
  unfold orient
  split <;> simp [Complex.sq_norm,Complex.normSq_apply,sqLength] <;> ring

theorem orient_sub (i : Site) (x y : Plane) :
    orient b i (x-y) = orient b i x - orient b i y := by
  simp only [orient,Pi.sub_apply,Complex.ofReal_sub]
  split <;> ring

def magnification (m : ℝ) (i : Site) : ℝ := m * gain b i / LatticeAtlas.envelope (idx i 0)

theorem magnification_pos {m : ℝ} (hm : 0 < m) (i : Site) : 0 < magnification b m i :=
  div_pos (mul_pos hm (gain_pos b i)) (LatticeAtlas.envelope_pos _)

theorem selected_exact (m : ℝ) (y : Labels) (i : Site) :
    orient b i (selected b ρ (m • y) i) =
      (magnification b m i : ℂ) * (y (posMode i) - other b i y) := by
  rw [selected,Packet.Chart.rawP_scale,Packet.Chart.rawQ_scale,magnification,gain_eq]
  by_cases hw : 1 ≤ b.width i <;>
    apply Complex.ext <;>
    simp [orient,other,posMode,rawP,rawQ,sumLabel,diffLabel,hw,div_eq_mul_inv] <;> ring

def center (m : ℝ) (d : Site → Plane) (i : Site) (y : Labels) : ℂ :=
  other b i y + orient b i (d i) / (magnification b m i : ℂ)

theorem center_meas (m : ℝ) (d : Site → Plane) (i : Site) :
    Measurable (center b m d i) := by
  unfold center other
  split <;> fun_prop

theorem center_stable (m : ℝ) (d : Site → Plane) (i j : Site) (y : Labels) (z : ℂ) :
    center b m d i (Function.update y (posMode j) z) = center b m d i y := by
  simp [center,other,posMode]

theorem selected_sq {m : ℝ} (hm : 0 < m) (d : Site → Plane) (i : Site) (y : Labels) :
    sqLength (selected b ρ (m • y) i - d i) =
      (magnification b m i * dist (y (posMode i)) (center b m d i y))^2 := by
  have hm' : (magnification b m i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (magnification_pos b hm i).ne'
  rw [← orient_sq b i,orient_sub,selected_exact,center,dist_eq_norm,sub_add_eq_sub_sub]
  rw [show (magnification b m i:ℂ) * (y (posMode i) - other b i y) - orient b i (d i) =
      (magnification b m i:ℂ) * (y (posMode i) - other b i y -
        orient b i (d i) / (magnification b m i:ℂ)) by rw [mul_sub _ (_-_) _,mul_div_cancel₀ _ hm'],
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (magnification_pos b hm i)]

#print axioms selected_sq

end ADM.Quantum.AntiWick.Infinite.Shell
