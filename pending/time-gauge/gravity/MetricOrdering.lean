import MetricPositivity

/-!
# The ordering correction and the independent shift obstruction

A real multiple of a first-order dilation changes the commutator by a
real multiple of the volume multiplier. The two-vector test still applies.
The second result uses only the action of spatial generators.
-/

noncomputable section
namespace Wheeler.Positivity
open FieldTest Domain

variable {Q L V P K : Type}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {C : Calculus Q L V P} {J : Wave C.value →ₗ[ℂ] K}

section Dilation
variable {u : L → L}

/-- The derivative may be any rule on atoms which descends to functions.
    For a first variation this is provided by Calculus.preserve_delta. -/
def corrected (loc : C.Locality) (n : C.Normal) (β : ℝ)
    (e : Preserves C.value (Poly.delta u)) : Module.End ℂ (Wave C.value) :=
  Calculus.H loc n + (β : ℂ) • e.op

theorem dilation_comm {x : Q → L → ℝ} (e : Preserves x (Poly.delta u)) (v : L)
    {r : ℝ} (rate : ∀ q, x q (u v) = r * x q v) (p : Wave x) :
    comm e.op (mult x v) p = (r : ℂ) • mult x v p := by
  obtain ⟨a,b,rfl⟩ := Domain.cases x p
  rw [comm_apply, mult_wave, Preserves.op_wave, Preserves.op_wave, mult_wave]
  apply Subtype.ext
  funext q
  simp [wave, amp, rate]
  ring

theorem corrected_comm (loc : C.Locality) (n : C.Normal) (β : ℝ)
    (e : Preserves C.value (Poly.delta u)) (v : L) {r : ℝ}
    (rate : ∀ q, C.value q (u v) = r * C.value q v) (p : Wave C.value) :
    comm (corrected loc n β e) (mult C.value v) p =
      comm (Calculus.H loc n) (mult C.value v) p + ((β * r : ℝ) : ℂ) • mult C.value v p := by
  rw [Complex.ofReal_mul, mul_smul, ← dilation_comm e v rate p]
  simp only [comm_apply, corrected, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul, smul_sub]
  abel

/-- For E acting by δq = q, use rate r = 3/2. β is completely unrestricted.
    The assumptions concern symmetry of the corrected operator alone and
    of multiplication. No separate symmetry of the dilation is used. -/
theorem corrected_null (loc : C.Locality) (n : C.Normal) (β : ℝ)
    (e : Preserves C.value (Poly.delta u)) (v : L) {r : ℝ}
    (rate : ∀ q, C.value q (u v) = r * C.value q v)
    (hΓ : ∀ q, C.value q (n.N v v) = -3 / 8 * C.value q v)
    (hH : formSymmetric J (corrected loc n β e)) (hV : formSymmetric J (mult C.value v)) :
    J (atom C.value v) = 0 := by
  rw [← mult_unit]
  apply comm_null hH hV (unit C.value) (a := 3 / 4) (c := β * r) (by norm_num)
  · rw [corrected_comm loc n β e v rate, comm_unit, zero_add]
  · rw [mult_unit, corrected_comm loc n β e v rate, comm_volume loc n v hΓ]

end Dilation

section Spatial
open TorusSpace

/-- The metric shift is −i times a derivative. The minus sign on
    smeared volumes from integration by parts therefore leaves +i. -/
theorem shift_atom (s : C.Shift) (v w : L)
    (act : ∀ q, C.value q (s.S v) = -C.value q w) :
    Calculus.D s (atom C.value v) = Complex.I • atom C.value w := by
  rw [atom, Calculus.D_wave]
  apply Subtype.ext
  funext q
  simp [wave, amp, atom, act]

def axisShift (i : Fin 3) (h : R) : Fin 3 → R := fun j => if j = i then h else 0

theorem axis_dir (i : Fin 3) (h f : R) :
    chart.dir (axisShift i h) f = h * chart.d i f := by
  simp [Electric.Chart.dir, axisShift, ite_mul]

variable (s : (Fin 3 → R) → C.Shift) (vol : R → L)
  (hadd : ∀ q f g, C.value q (vol (f + g)) = C.value q (vol f) + C.value q (vol g))
  (hX : ∀ q X f, C.value q ((s X).S (vol f)) = -C.value q (vol (chart.dir X f)))

include hadd hX in
theorem transport :
    Transport (fun f => atom C.value (vol f))
      (fun i h => Calculus.D (s (axisShift i h))) where
  add f g := by
    apply Subtype.ext
    funext q
    rw [Submodule.coe_add, Pi.add_apply, atom_apply, atom_apply, atom_apply,
      hadd, Complex.ofReal_add]
  act i h f := shift_atom _ _ _ fun q => by rw [hX, axis_dir]

include hadd hX in
/-- Every smeared volume wave is null under spatial symmetry alone.
    Neither the normal operator nor the volume multiplier is used. -/
theorem spatial_null (hs : ∀ X, formSymmetric J (Calculus.D (s X))) (f : R) :
    J (atom C.value (vol f)) = 0 :=
  (transport s vol hadd hX).all_null (fun _ _ => hs _) f

include hadd hX in
theorem spatial_no_faithful (hs : ∀ X, formSymmetric J (Calculus.D (s X)))
    {q : Q} (nz : C.value q (vol 1) ≠ 0) : ¬ Function.Injective J :=
  not_injective (spatial_null s vol hadd hX hs 1) nz

end Spatial

#print axioms dilation_comm
#print axioms corrected_comm
#print axioms corrected_null
#print axioms shift_atom
#print axioms transport
#print axioms spatial_null
#print axioms spatial_no_faithful
end Wheeler.Positivity
