import GowdyVolumeJoinBase

/-! # One-site action independent of the total number of sites

The density momentum carries the reciprocal lattice spacing. The
integrated momentum in the seven generators cancels that factor,
including in the degenerate case of zero field mesh. -/

noncomputable section
namespace ADM.Gowdy.VolumeJoin
open VolumeRotor VolumeTrial VolumeSeam
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
open VolumeGraph (spacing spacing_pos)
variable {N L m : ℕ} [NeZero N] [NeZero L] [NeZero m]

theorem scaled_apply (a b : ℝ) (i : ZMod N) (u : ZMod m × ZMod m)
    (x : Space N m) (c : Config N m) :
    (spacing N • momentum a b i u) x c =
      -Complex.I * ((b/(2*a) : ℝ) : ℂ) * (x (c+kick i u) - x (c-kick i u)) := by
  have hf : spacing N * factor N a b = b/(2*a) := by
    rw [factor,← div_div,mul_div_cancel₀ _ (spacing_pos N).ne']
  rw [ContinuousLinearMap.smul_apply,PiLp.smul_apply,Complex.real_smul,
    momentum_apply,← hf,Complex.ofReal_mul]
  ring

omit [NeZero N] [NeZero m] in
private theorem zero_kick (i : ZMod N) : kick (m := m) i 0 = 0 := by
  funext k
  simp [kick_apply]

omit [NeZero N] [NeZero m] in
private theorem neg_kick (i : ZMod N) (u : ZMod m × ZMod m) :
    kick i (-u) = -kick i u := by
  funext k
  by_cases h : k = i <;> simp [kick_apply,h]

/-- Agreement up to a common scalar on a single-site fiber is enough
to intertwine the seven generators there. -/
theorem generator_local (δ η hbar : ℝ) (k : Fin 7)
    {i : ZMod N} {j : ZMod L} {x : Space N m} {y : Space L m}
    {c : Config N m} {d : Config L m} {w : ℂ} (hc : c i = d j)
    (h : ∀ u, x (c + kick i u) = y (d + kick j u) * w) :
    generators N m δ η hbar (i,k) x c = generators L m δ η hbar (j,k) y d * w := by
  have h0 : x c = y d * w := by
    have hx := h 0
    rw [zero_kick,zero_kick,add_zero,add_zero] at hx
    exact hx
  have h' (u : ZMod m × ZMod m) : x (c - kick i u) = y (d - kick j u) * w := by
    rw [sub_eq_add_neg,sub_eq_add_neg,← neg_kick,← neg_kick]
    exact h (-u)
  have hq : readQ δ i c = readQ δ j d := by rw [readQ,readQ,hc]
  have hp : readPsi η i c = readPsi η j d := by rw [readPsi,readPsi,hc]
  fin_cases k
  · exact (zero_mul w).symm
  · change (lattice N m δ η hbar).q i x c = (lattice L m δ η hbar).q j y d * w
    rw [q_apply,q_apply,h0,hq,mul_assoc]
  · change (spacing N • momentum δ hbar i (1,0)) x c =
      (spacing L • momentum δ hbar j (1,0)) y d * w
    rw [scaled_apply,scaled_apply,h,h',← sub_mul,← mul_assoc _ _ w]
  · change (lattice N m δ η hbar).ψ i x c = (lattice L m δ η hbar).ψ j y d * w
    rw [ψ_apply,ψ_apply,h0,hp,mul_assoc]
  · change (spacing N • momentum η hbar i (0,1)) x c =
      (spacing L • momentum η hbar j (0,1)) y d * w
    rw [scaled_apply,scaled_apply,h,h',← sub_mul,← mul_assoc _ _ w]
  · change (lattice N m δ η hbar).up i x c = (lattice L m δ η hbar).up j y d * w
    rw [up_apply,up_apply,h0,hq,mul_assoc]
  · change (lattice N m δ η hbar).down i x c = (lattice L m δ η hbar).down j y d * w
    rw [down_apply,down_apply,h0,hq,mul_assoc]

#print axioms scaled_apply
#print axioms generator_local

end ADM.Gowdy.VolumeJoin
