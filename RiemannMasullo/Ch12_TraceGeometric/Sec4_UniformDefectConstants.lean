module

public import RiemannMasullo.Ch03_IdelicZeta.Sec3_RhoGrowthUniform
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedPhaseDecay
import RiemannMasullo.ForMathlib.Analysis.Distribution.FourierMultiplierDecay

/-!
# Constants of the projection defect, uniform in the angular type

Row B4 of the uniform domination of the projection defects over the angular types in Theorem
12.4.1.1 (#7354). The explicit defect bound B1
(`norm_hilbertTrace_projectionDefect_le_of_columnRowBounds_floor`) needs, for the kernels
`Hᵢ = M(χ) uᵢ` of the flat factorization (`exists_sLocalFullReflected_flatFactorization_angular`),
a decay constant `Dᵢ` with `‖Hᵢ t‖ ≤ Dᵢ (1 + |t|) ^ (-K₀)`. Here `M(χ)` is the Fourier multiplier
by the Tate phase of the character `χ` extending the type, and the kernels `uᵢ` do not depend on
the type.

* `exists_norm_fourierMultiplier_criticalPhase_le_uniform`. For every order `K` there are `C` and
  a Schwartz seminorm `q` (of the Fourier transform) such that
  `‖M(χ) u t‖ ≤ C (1 + R) ^ (d/2) q(u) (1 + |t|) ^ (-K)` for all characters `χ` whose finite parts
  are unramified twists of a fixed finite family and whose archimedean parameters are at most `R`,
  `d` the number of infinite places. It combines the uniform bound B3 on the derivatives of the
  Tate phase (`exists_norm_iteratedDeriv_criticalPhase_le_uniform`) with the decay of Fourier
  multipliers with explicit constants (`norm_fourierMultiplierCLM_apply_le`).
-/

@[expose] public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing FourierTransform SchwartzMap

namespace RiemannMasullo

section UniformKernelDecay

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "hmₛ" => (isProperMap_sIdeleQuotientNorm F S).continuous
local notation "m∞(" w ")" => ((Units.map nnNormHom.toMonoidHom) ^ InfinitePlace.mult w :
  (InfinitePlace.Completion w)ˣ →* ℝ≥0ˣ)
local notation "m𝔭(" v ")" => (Units.map nnNormHom.toMonoidHom :
  (HeightOneSpectrum.adicCompletion F v)ˣ →* ℝ≥0ˣ)
local notation "h𝔭(" v ")" => continuous_finiteLocalModule v
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) mₛ hmₛ ((circleToComplex).comp χ)
local notation "chart𝔭[" v "," χ "]" =>
  quasiCharacterNormTwist m𝔭(v) h𝔭(v) ((circleToComplex).comp χ)
local notation "realModel(" hw ")" => InfinitePlace.Completion.ringEquivRealOfIsReal hw
local notation "complexModel(" hw ")" => InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
local notation "realShape[" hw "," c "," z "," a "]" => (∀ x : ℝˣ,
  c (Units.map (realModel(hw)).symm.toMonoidHom x) =
    (‖(x : ℝ)‖ : ℂ) ^ (z : ℂ) * (if 0 < (x : ℝ) then 1 else (-1 : ℂ)) ^ (a : Fin 2).val)
local notation "complexShape[" hw "," c "," z "," r "]" => (∀ x : ℂˣ,
  c (Units.map (complexModel(hw)).symm.toMonoidHom x) =
    ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z : ℂ) * ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ (r : ℤ))
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I))
local notation "M(" χ ")" => SchwartzMap.fourierMultiplierCLM ℂ (phase(χ))

/-- `1 + R + |ξ| ≤ (1 + R) (1 + |ξ|)`, raised to a nonnegative power. -/
private theorem one_add_add_rpow_le {R ξ e : ℝ} (hR : 0 ≤ R) (he : 0 ≤ e) :
    (1 + R + |ξ|) ^ e ≤ (1 + R) ^ e * (1 + |ξ|) ^ e := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ he
  nlinarith [abs_nonneg ξ]

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519.
Decay of the phase multiplier of a fixed kernel, uniformly in the character (row B4 of #7354).
Let `Φfin v` be a finite set of unitary characters of the units of the completion at each
`v ∈ S`, and `K : ℕ`. There are `C ≥ 0` and `k : ℕ` such that for every unitary character `χ` of
`Jₛ` and every `R ≥ 0` satisfying the hypotheses of
`exists_norm_iteratedDeriv_criticalPhase_le_uniform` (finite parts unramified twists of members of
`Φfin`, archimedean parameters at most `R`), every Schwartz function `u` and every `t`,
`‖M(χ) u t‖ ≤ C (1 + R) ^ (d/2) q(u) (1 + |t|) ^ (-K)`, where `M(χ)` is the Fourier multiplier
by the Tate phase on the critical line, `d` is the number of infinite places and `q(u)` is the
supremum of the Schwartz seminorms of order at most `(k, K)` of `𝓕 u`.
Reconstruction: the paper does not bound the kernels of the projection defect; this is the decay
constant `D` of the explicit defect bound for the kernels `M(χ) uᵢ` of the radial split, with its
dependence on the character. -/
theorem exists_norm_fourierMultiplier_criticalPhase_le_uniform
    (Φfin : ∀ v : S, Finset (PontryaginDual (v.val.adicCompletion F)ˣ)) (K : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (χ : PontryaginDual Jₛ) (R : ℝ), 0 ≤ R →
      (∀ v : S, ∃ η₀ ∈ Φfin v, ∃ τ : ℝ,
        sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I)) →
      (∀ (w : InfinitePlace F) (hw : w.IsReal) (t : ℂ) (a : Fin 2),
        realShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, a] → ‖t‖ ≤ R) →
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (t : ℂ) (r : ℤ),
        complexShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, r] →
          ‖t‖ + |(r : ℝ)| ≤ R) →
      ∀ (u : 𝓢(ℝ, ℂ)) (t : ℝ),
        ‖M(χ) u t‖ ≤ C * (1 + R) ^ ((Fintype.card (InfinitePlace F) : ℝ) / 2) *
          (Finset.Iic (k, K)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) (𝓕 u) *
            (1 + |t|) ^ (-(K : ℝ)) := by
  set e : ℝ := (Fintype.card (InfinitePlace F) : ℝ) / 2 with he
  have he0 : 0 ≤ e := by positivity
  choose Cj hCj0 hCj using fun j : ℕ ↦ exists_norm_iteratedDeriv_criticalPhase_le_uniform Φfin j
  set A₀ : ℝ := ∑ j ∈ Finset.range (K + 1), Cj j with hA₀
  have hA₀0 : 0 ≤ A₀ := Finset.sum_nonneg fun j _ ↦ hCj0 j
  obtain ⟨C, k, hC, hdec⟩ := norm_fourierMultiplierCLM_apply_le K e
  refine ⟨C * A₀, k, mul_nonneg hC hA₀0, fun χ R hR hfin hreal hcplx u t ↦ ?_⟩
  have hb : ∀ j ≤ K, ∀ ξ, ‖iteratedDeriv j (phase(χ)) ξ‖ ≤ (A₀ * (1 + R) ^ e) * (1 + |ξ|) ^ e := by
    intro j hj ξ
    have hCjA : Cj j ≤ A₀ := Finset.single_le_sum (f := Cj) (fun i _ ↦ hCj0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    calc ‖iteratedDeriv j (phase(χ)) ξ‖ ≤ Cj j * (1 + R + |ξ|) ^ e :=
          hCj j χ R hR hfin hreal hcplx ξ
      _ ≤ A₀ * ((1 + R) ^ e * (1 + |ξ|) ^ e) :=
          mul_le_mul hCjA (one_add_add_rpow_le hR he0) (by positivity) hA₀0
      _ = (A₀ * (1 + R) ^ e) * (1 + |ξ|) ^ e := by ring
  refine (hdec (phase(χ)) (hasTemperateGrowth_criticalPhase χ) _ hb u t).trans_eq ?_
  ring

end UniformKernelDecay

end RiemannMasullo
