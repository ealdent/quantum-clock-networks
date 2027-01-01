# Single-slot matrix units and the physical shear readout

## Direct application

Import `TorusFluctUnitVacuum` and use
`Fluct.vacuum_shear_clock window β hw ρ` in `ADM.Quantum.Osgood`.
Here `u : TorusAtlas.Atlas s c`, `window : TorusAtlas.Clip.Window u A`,
`β : ScaleTT.Frame`, `hw : ∀ i, β.width i = 1` fixes the wave widths,
and `ρ : TorusQuantum.Width` is the common positive shear width. The
atlas already requires `c ≠ 0`. There are no separate trajectory, Taylor,
energy or ODE hypotheses at this entry point.

```lean
theorem vacuum_shear_clock (window : Window u A) (β : ScaleTT.Frame)
    (hw : ∀ i, β.width i = 1) (ρ : TorusQuantum.Width) :
    ∃ τ Γ : ℝ, 0 < τ ∧ τ ≤ A ∧ 0 < Γ ∧
      (∀ j : Fin 5, IsSelfAdjoint (shearReadout j) ∧ ‖shearReadout j‖ = 1 / 2) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : Fin 5, ∀ t₁ t₂ : ℝ, |t₁| ≤ τ → |t₂| ≤ τ →
        Γ * |t₂ - t₁| ≤
        |expect (shearReadout j) (clockU (atPlanck β h) ρ window t₂ vacuum) -
          expect (shearReadout j) (clockU (atPlanck β h) ρ window t₁ vacuum)|
```

The sharper statement `vacuum_shear_separation window β hw ρ` gives
the interval radius `τ = min A (1 / (24 * (1 + |g|)))` and lower slope
`Γ = |g| * b 0 / 2`, with `g = Noise.linearPrice c s ρ = (-4/c) * exp (-(3*s)) * ρ.val^2`.
The interval, slope and sufficiently small parameter threshold are common
to all five shears. The conclusion concerns expectations on identically
prepared states. It provides neither a single-shot time estimate nor an
explicit numerical threshold on the Planck parameter.

For convergence of any fixed pair, use
`(Fluct.vacuum_shear_approx window β hw ρ j).uniform n m ε hε`
or its `uniform_deriv` counterpart. The physical readout is
`(-Complex.I / 2) • (shearMatrixUnit j 0 2 - shearMatrixUnit j 2 0)`.
The sign agrees with the imaginary part of the first off-diagonal entry.

### Why the model estimates suffice

Write `h = m²` for the frame Planck parameter, with `m > 0`, and let `e`
be the spectator energy. The scalar inequality
`m^(9/4) + m * e^(5/8) ≤ h^(1/8) * (2*h + e)` follows by applying
`r^(5/8) ≤ 1 + r` to `r = e/h`. Multiplying by the constant from
`Noise.shear_expansion` gives the affine spectator probe `unitMeterCost`.
The erased energy is bounded by the full meter. For a normalized state
with meter expectation at most `B * h^(9/10)` and `0 < h ≤ 1`,
`unitMeterCost_rate` bounds the scaled expectation by
`C * (2+B) * h^(1/40)`. This tends to zero uniformly in time.
`Noise.evolved_load` supplies exactly the needed estimate because
`m^(9/5) = h^(9/10)`. The exponent `1/40` applies to the scaled cost and
hence to each fixed entry's ODE residual up to its matrix-unit constant.

## Abstract trajectory and commutator interfaces

Use `import TorusFluctUnit` for the matrix units and commutator alone. Use
`import TorusFluctUnitClock` for the physical vacuum path, fixed readout and
the ODE results as well. The namespace is `ADM.Quantum.Osgood.Fluct`.

The intermediate theorem `vacuumEntries_approx` has two model-specific inputs. The first is the
Taylor estimate below with a nonnegative spectator probe `G h t`. The second
is `UniformZero` of its expectation divided by the frame's Planck constant.
The coefficient in the Taylor estimate includes that Planck constant.
The frame family `β` can be `atPlanck frame`.

```lean
have ha := Fluct.vacuumEntries_approx (j:=j) (β:=β) (ρ:=ρ) (window:=window)
  (gain:=gain) (T:=T) (k:=4) (G:=G) hs he
exact Fluct.shearReadout_separation ha hgain hT
```

When `gain ≠ 0` and `0 < T`, this gives one `0 < τ ≤ T` and, for all
sufficiently small positive parameters, a lower bound
`|gain| * b 0 / 2 * |t₂ - t₁|` on the absolute difference between the two
expectations for every pair of times in `[-τ, τ]`. The physical operator
`shearReadout j` is fixed, self-adjoint, and has norm exactly `1/2`. Its
expectation on any neutral state is the imaginary part of `unitEntry (.inl j) x.val 0 1`.
The last four modules below supply both inputs for the clipped gravitational
Hamiltonian with the stated widths.

```lean
theorem vacuumEntries_approx {G : ℝ → ℝ → Probe AllMode} {k : ℕ}
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      (∀ z, 0 ≤ (G h t).value z) ∧
      (∀ z w, (G h t).value (Function.update z (.inl j) w) = (G h t).value z) ∧
      (∀ z, |(clockK (β h) ρ window t).value z -
        (clockK (β h) ρ window t).value (Function.update z (.inl j) 0) -
        ((β h).hbar * lambda gain t) * (2 * (z (.inl j)).im^2)| ≤
        (1 + ‖z (.inl j)‖^k) * (G h t).value z))
    (he : UniformZero (𝓝[>] (0:ℝ)) T (fun h t =>
      expect (G h t).op (fockPath (β h) ρ window vacuum t) / (β h).hbar)) :
    Approx gain T (vacuumEntries j β ρ window)
```

## Full Fock interface

The operator accepts every `i : AllMode`. The shears are `Sum.inl j` for
`j : Fin 5`. The names `b`, `d`, `lambda`, `rhs` and `Approx` refer to
`TorusFluctODEBase`. The signatures below use `open AntiWick (Fock)`,
`open AntiWick.Infinite (AllMode vacuum)` and `open scoped InnerProductSpace`
inside the stated namespace.

```lean
def E (i : AllMode) (n m : ℕ) : Fock AllMode →L[ℂ] Fock AllMode
theorem E_norm (i : AllMode) (n m : ℕ) : ‖E i n m‖ ≤ 1
theorem E_adjoint (i : AllMode) (n m : ℕ) : (E i n m).adjoint = E i m n
theorem E_vacuum (i : AllMode) (n m : ℕ) :
    ⟪vacuum.val, E i n m vacuum.val⟫_ℂ = if n = 0 ∧ m = 0 then 1 else 0

def unitEntry (i : AllMode) (x : Fock AllMode) (n m : ℕ) : ℂ :=
  ⟪x, E i (2*n) (2*m) x⟫_ℂ

theorem unitEntry_bound (i : AllMode) {x : Fock AllMode} (hx : ‖x‖ ≤ 1) (n m : ℕ) :
    ‖unitEntry i x n m‖ ≤ 1
theorem unitEntry_initial (i : AllMode) (n m : ℕ) :
    unitEntry i vacuum.val n m = if n = 0 ∧ m = 0 then 1 else 0

theorem unit_commutator (n m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : AllMode) (F C : Probe AllMode) (a : ℝ),
      (∀ z, 0 ≤ C.value z) →
      (∀ z w, C.value (Function.update z i w) = C.value z) →
      (∀ z, |F.value z - F.value (Function.update z i 0) - a * (2 * (z i).im^2)| ≤
        (1 + ‖z i‖^4) * C.value z) →
      ∀ x : Fock AllMode,
        ‖⟪x, (F.op * E i (2*n) (2*m) - E i (2*n) (2*m) * F.op) x⟫_ℂ -
          (a : ℂ) * ((2*(n:ℂ) - 2*(m:ℂ))*unitEntry i x n m -
            b n*unitEntry i x (n+1) m - d n*unitEntry i x (n-1) m +
            b m*unitEntry i x n (m+1) + d m*unitEntry i x n (m-1))‖ ≤ D * expect C.op x
```

The stronger theorem `unit_commutator_pow (k n m : ℕ)` permits every fixed
natural power `k`. The direct call `unit_commutator_bound hc hi hf n m x`
gives the explicit constant
`unitCost k n m = (1 + rise (2*n) k) + (1 + rise (2*m) k)`.
Here `rise p k` multiplies the square roots of the integers from `p+1` through
`p+k`, with empty product one. No particle or energy bound on the input is needed.

For a general full-space trajectory, `unitEntry_deriv i n m hv` uses the
Schrödinger derivative `hv`. The estimate `unitEntry_deriv_bound hh hv hc hi hf n m`
gives the residual in `rhs` bounded by `unitCost k n m * (expect C.op (v t) / h)`.
The family lemma `unitEntry_approx hb h0 hs he` then yields `Approx`.

## Proof details

1. Separate each occupation multiset into a count at the chosen slot and
   a multiset without that slot. Insert a prescribed count by an isometry.
   Composition with its counterpart's adjoint gives the exact matrix-unit
   laws, including spectator identity and the vacuum entries.
2. Resample one complex coordinate using `Shell.resample`. Factor the two
   occupation monomials in that coordinate. Gaussian orthogonality leaves
   identical diagonal blocks and zero off-diagonal blocks for every spectator
   probe. Thus its operator commutes with the units. Positivity gives
   `expect C.op (E i n m x) ≤ expect C.op x`.
3. Use `Occupation.raised_analyze_ae` on the selected output. Multiplication
   by a conjugate coordinate raises its occupation with the exact square-root
   factor. This places the entire polynomial on the selected output before
   applying the scalar inequality `2uv ≤ u² + v²` and integrating.
4. The quadratic times that output lies in Gaussian L². Project it back by the
   adjoint of analysis and compute each coefficient against a basis vector.
   The diagonal is `2*n + 1`, the upper and lower terms are `-b n` and `-d n`,
   and the lower coefficient vanishes at zero. Subtracting the adjoint formula
   cancels the extra one and the complete frozen spectator operator.
5. The physical calculation uses the existing `fockPath_deriv`, the unitary
   action of `clockU` and the known vacuum initial state. The two matrix units
   in `shearReadout` preserve translation momentum because shear labels have
   zero charge. `Approx.separation` supplies the final time estimate.

## Build order and direct dependencies

Each row used `"$LEAN" --trust=0 -DwarningAsError=true -j2 -o NAME.olean NAME.lean`.
The external ODE modules must already be available in the search path.

| Module | Reports | Direct imports |
| --- | ---: | --- |
| `TorusFluctUnitBase` | 7 | `TorusFluctODEBase` |
| `TorusFluctUnitRest` | 3 | `TorusFluctUnitBase`, `TorusShellSlice`, `TorusQuadraticTestBase` |
| `TorusFluctUnitRaise` | 5 | `TorusFluctUnitBase`, `TorusOccupationMoment` |
| `TorusFluctUnitWeight` | 1 | `TorusFluctUnitRaise`, `TorusFluctUnitRest` |
| `TorusFluctUnitQuadratic` | 3 | `TorusFluctUnitRaise` |
| `TorusFluctUnitEven` | 4 | `TorusFluctUnitQuadratic` |
| `TorusFluctUnitError` | 1 | `TorusFluctUnitWeight`, `TorusFluctUnitEven` |
| `TorusFluctUnit` | 4 | `TorusFluctUnitError` |
| `TorusFluctUnitDynamics` | 3 | `TorusFluctUnit` |
| `TorusFluctUnitPhysical` | 7 | `TorusFluctUnitEven` |
| `TorusFluctUnitClock` | 2 | `TorusFluctUnitDynamics`, `TorusFluctUnitPhysical`, `TorusFluctODE`, `TorusOrbitBoundDynamics` |
| `TorusFluctUnitPrice` | 4 | `TorusFluctUnitClock`, `TorusFluctFields`, `TorusFluctShear` |
| `TorusFluctUnitRate` | 2 | `TorusFluctUnitPrice` |
| `TorusFluctUnitEnergy` | 5 | `TorusFluctUnitRate`, `TorusFluctGrowth` |
| `TorusFluctUnitVacuum` | 3 | `TorusFluctUnitEnergy`, `TorusFluctEnergy` |
