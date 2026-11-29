module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeFiniteTrace

/-! # Trace cancellation between disjoint source windows -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate SchwartzMap

namespace RiemannMasullo.OnePrimePW

local notation "ℋ" => Lp ℂ 2 (volume : Measure ℝ)
local notation "μ₂" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- Pair two finite syntheses whose source windows may differ. -/
def mixedWindowProduct (X a b c d : ℝ) (r s : ℝ × ℝ → ℂ)
    (hr : Continuous r) (hs : Continuous s) : nuclearEndomorphisms ℋ :=
  ⟨(integralKernelOperator volume (transposeKernel (windowKernelLp X a b r hr))).val.comp
      (windowSynthesis X c d s hs).val, nuclear_hilbertSchmidt_comp _ _⟩

/-- If the first row is real, the transposed synthesis is its Hilbert adjoint. -/
theorem mixedWindowProduct_val {X a b c d : ℝ} {r s : ℝ × ℝ → ℂ}
    (hr : Continuous r) (hs : Continuous s) (hreal : ∀ z, conj (r z) = r z) :
    (mixedWindowProduct X a b c d r s hr hs).val =
      (windowSynthesis X a b r hr).val.adjoint * (windowSynthesis X c d s hs).val := by
  change (integralKernelOperator volume (transposeKernel (windowKernelLp X a b r hr))).val.comp _ = _
  rw [integralKernelOperator_transpose_windowKernelLp hr hreal]
  rfl

/-- A pair of syntheses on disjoint source windows has zero trace. -/
theorem hilbertTrace_mixedWindowProduct_eq_zero {X a b c d : ℝ} {r s : ℝ × ℝ → ℂ}
    (hr : Continuous r) (hs : Continuous s) (hdisj : Disjoint (Ioc a b) (Ioc c d)) :
    hilbertTrace (mixedWindowProduct X a b c d r s hr hs) = 0 := by
  let kr := windowKernelLp X a b r hr
  let ks := windowKernelLp X c d s hs
  let hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hkr : kr =ᵐ[μ₂] windowKernel X a b r := (windowKernel_memLp X a b hr).coeFn_toLp
  have hks : ks =ᵐ[μ₂] windowKernel X c d s := (windowKernel_memLp X c d hs).coeFn_toLp
  have hzero : (fun z : ℝ × ℝ ↦ transposeKernel kr z * ks z.swap) =ᵐ[μ₂] 0 := by
    filter_upwards [Lp.coeFn_compMeasurePreserving kr hswap,
      hswap.quasiMeasurePreserving.ae_eq_comp hkr,
      hswap.quasiMeasurePreserving.ae_eq_comp hks] with z hT hR hS
    change transposeKernel kr z = kr z.swap at hT
    change kr z.swap = windowKernel X a b r z.swap at hR
    change ks z.swap = windowKernel X c d s z.swap at hS
    change transposeKernel kr z * ks z.swap = 0
    rw [hT, hR, hS]
    by_cases hz : z.swap ∈ Ioc 0 X ×ˢ Ioc a b
    · have hz' : z.swap ∉ Ioc 0 X ×ˢ Ioc c d := fun h ↦ Set.disjoint_left.mp hdisj hz.2 h.2
      simp [windowKernel, hz']
    · simp [windowKernel, hz]
  change hilbertTrace ⟨(integralKernelOperator volume (transposeKernel kr)).val.comp
    (integralKernelOperator volume ks).val, nuclear_hilbertSchmidt_comp _ _⟩ = 0
  rw [hilbertTrace_integralKernelOperator_comp_of_hilbertSchmidt, integral_congr_ae hzero]
  exact integral_zero _ _

/-- The ordinary cosine row on the low band. -/
def lowRawRow (z : ℝ × ℝ) : ℂ :=
  ((2 * Real.cos (2 * Real.pi * z.1 * z.2) : ℝ) : ℂ)

/-- The low-band cosine row is jointly continuous. -/
theorem lowRawRow_continuous : Continuous lowRawRow := by
  unfold lowRawRow
  fun_prop

private theorem lowRawRow_conj (z : ℝ × ℝ) : conj (lowRawRow z) = lowRawRow z := by
  rw [lowRawRow, Complex.conj_ofReal]

/-- The ordinary low-band row after applying the dilation test. -/
def lowSmoothedRow (g : 𝓢(ℝ, ℂ)) (z : ℝ × ℝ) : ℂ :=
  (2 : ℝ) • g (z.1 * z.2)

/-- The smoothed low-band row is jointly continuous. -/
theorem lowSmoothedRow_continuous (g : 𝓢(ℝ, ℂ)) : Continuous (lowSmoothedRow g) :=
  (g.continuous.comp (continuous_fst.mul continuous_snd)).const_smul (2 : ℝ)

/-- The unsmoothed synthesis on the low source interval. -/
def lowRawSynthesis (p X : ℝ) : hilbertSchmidtOperators ℋ ℋ :=
  windowSynthesis X 0 p⁻¹ lowRawRow lowRawRow_continuous

/-- The smoothed synthesis on the low source interval. -/
def lowSmoothedSynthesis (p X : ℝ) (g : 𝓢(ℝ, ℂ)) : hilbertSchmidtOperators ℋ ℋ :=
  windowSynthesis X 0 p⁻¹ (lowSmoothedRow g) (lowSmoothedRow_continuous g)

/-- The mixed product pairing the low raw row with the exterior smoothed row. -/
def finiteLowToExterior (p X : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) : nuclearEndomorphisms ℋ :=
  mixedWindowProduct X 0 p⁻¹ p⁻¹ 1 lowRawRow (finiteShellDilationRow p g n)
    lowRawRow_continuous (continuous_finiteShellDilationRow p g n)

/-- The mixed product pairing the exterior raw row with the low smoothed row. -/
def finiteExteriorToLow (p X : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) : nuclearEndomorphisms ℋ :=
  mixedWindowProduct X p⁻¹ 1 0 p⁻¹ (finiteShellCosineRow p n) (lowSmoothedRow g)
    (continuous_finiteShellCosineRow p n) (lowSmoothedRow_continuous g)

/-- The whole finite synthesis product, including the two mixed terms. -/
def finiteFullOnePrimeProduct (p X : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) : nuclearEndomorphisms ℋ :=
  finiteOnePrimeProduct p X g n + (finiteLowToExterior p X g n + finiteExteriorToLow p X g n)

/-- The full finite operator pairs the sum of the two raw syntheses with the
sum of the two smoothed syntheses. -/
theorem finiteFullOnePrimeProduct_val (p X : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    (finiteFullOnePrimeProduct p X g n).val =
      ((lowRawSynthesis p X).val +
        (windowSynthesis X p⁻¹ 1 (finiteShellCosineRow p n)
          (continuous_finiteShellCosineRow p n)).val).adjoint *
      ((lowSmoothedSynthesis p X g).val +
        (windowSynthesis X p⁻¹ 1 (finiteShellDilationRow p g n)
          (continuous_finiteShellDilationRow p g n)).val) := by
  have hext (z : ℝ × ℝ) : conj (finiteShellCosineRow p n z) = finiteShellCosineRow p n z := by
    simp only [finiteShellCosineRow, map_mul, map_sum, Complex.conj_ofReal]
  have hlow : (finiteLowProduct p X g).val =
      (lowRawSynthesis p X).val.adjoint * (lowSmoothedSynthesis p X g).val := by
    change (mixedWindowProduct X 0 p⁻¹ 0 p⁻¹ lowRawRow (lowSmoothedRow g)
      lowRawRow_continuous (lowSmoothedRow_continuous g)).val = _
    exact mixedWindowProduct_val lowRawRow_continuous (lowSmoothedRow_continuous g) lowRawRow_conj
  simp only [finiteFullOnePrimeProduct, finiteOnePrimeProduct, Submodule.coe_add, hlow,
    finiteExteriorProduct_val, finiteLowToExterior, finiteExteriorToLow,
    mixedWindowProduct_val _ _ lowRawRow_conj, mixedWindowProduct_val _ _ hext,
    map_add, add_mul, mul_add]
  unfold lowRawSynthesis lowSmoothedSynthesis
  abel

/-- The two mixed terms have disjoint source windows, so the full finite trace
is the sum of the low-band and boundary-cell traces. -/
theorem hilbertTrace_finiteFullOnePrimeProduct (p X : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    hilbertTrace (finiteFullOnePrimeProduct p X g n) =
      hilbertTrace (finiteOnePrimeProduct p X g n) := by
  have hdisj : Disjoint (Ioc (0 : ℝ) p⁻¹) (Ioc p⁻¹ 1) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hle : hilbertTrace (finiteLowToExterior p X g n) = 0 :=
    hilbertTrace_mixedWindowProduct_eq_zero _ _ hdisj
  have hel : hilbertTrace (finiteExteriorToLow p X g n) = 0 :=
    hilbertTrace_mixedWindowProduct_eq_zero _ _ hdisj.symm
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := ℋ)
  unfold finiteFullOnePrimeProduct
  rw [← htr, map_add, map_add, htr, htr, htr, hle, hel, add_zero, add_zero]

end RiemannMasullo.OnePrimePW
