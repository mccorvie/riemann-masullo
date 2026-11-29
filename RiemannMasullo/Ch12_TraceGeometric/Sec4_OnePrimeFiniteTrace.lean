module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeModel
public import RiemannMasullo.AppC_LCTVS.Sec3b_HilbertSchmidtProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! # Finite-shell traces for the one-prime spatial floor

The cosine synthesis and the dilation-smoothed synthesis are
Hilbert–Schmidt on compact rectangles at every finite shell cutoff.
Their paired product has the explicit finite shell trace.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate SchwartzMap Topology

namespace RiemannMasullo.OnePrimePW

local notation "ℋ" => Lp ℂ 2 (volume : Measure ℝ)
local notation "μ₂" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- A rectangular kernel with spatial output in (0, X] and input in (a, b]. -/
def windowKernel (X a b : ℝ) (row : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  (Ioc 0 X ×ˢ Ioc a b).indicator row

/-- A continuous row restricted to a bounded rectangle lies in L². -/
theorem windowKernel_memLp (X a b : ℝ) {row : ℝ × ℝ → ℂ}
    (hrow : Continuous row) : MemLp (windowKernel X a b row) 2 μ₂ := by
  let S := Ioc 0 X ×ˢ Ioc a b
  let C := Icc 0 X ×ˢ Icc a b
  have hSC : S ⊆ C := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  let : IsFiniteMeasure (Measure.restrict μ₂ S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hSC).trans_lt hC.measure_lt_top).ne
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hrow.continuousOn
  exact (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr
    (MemLp.of_bound hrow.aestronglyMeasurable M
      ((ae_restrict_mem (μ := μ₂) hS).mono fun z hz ↦ hM z (hSC hz)))

/-- A compactly windowed continuous row as an L² kernel. -/
def windowKernelLp (X a b : ℝ) (row : ℝ × ℝ → ℂ) (hrow : Continuous row) :
    Lp ℂ 2 μ₂ :=
  (windowKernel_memLp X a b hrow).toLp (windowKernel X a b row)

/-- The finite-window synthesis obtained from the row kernel. -/
def windowSynthesis (X a b : ℝ) (row : ℝ × ℝ → ℂ) (hrow : Continuous row) :
    hilbertSchmidtOperators ℋ ℋ :=
  integralKernelOperator volume (windowKernelLp X a b row hrow)

/-- Evaluate a synthesis by integrating on its input window, with zero output
outside the spatial window. -/
theorem windowSynthesis_apply {X a b : ℝ} (hab : a ≤ b) (row : ℝ × ℝ → ℂ)
    (hr : Continuous row) (f : ℋ) :
    ∀ᵐ x ∂(volume : Measure ℝ), (windowSynthesis X a b row hr).val f x =
      (Ioc (0 : ℝ) X).indicator (fun x ↦ ∫ t in a..b, row (x, t) * f t) x := by
  let k := windowKernelLp X a b row hr
  have hk := (windowKernel_memLp X a b hr).coeFn_toLp
  filter_upwards [integralKernelOperator_apply volume k f, Measure.ae_ae_of_ae_prod hk] with x hx hrow
  change (integralKernelOperator volume k).val f x = _
  rw [hx.2]
  calc
    _ = ∫ t, windowKernel X a b row (x, t) * f t := by
      apply integral_congr_ae
      filter_upwards [hrow] with t ht using congrArg (· * f t) ht
    _ = _ := by
      by_cases hx : x ∈ Ioc (0 : ℝ) X
      · rw [indicator_of_mem hx, intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
        apply integral_congr_ae
        filter_upwards with t
        by_cases ht : t ∈ Ioc a b <;> simp [windowKernel, hx, ht]
      · rw [indicator_of_notMem hx]
        have hzero : (fun t ↦ windowKernel X a b row (x, t) * f t) = (fun _ : ℝ ↦ 0) := by
          funext t
          simp [windowKernel, hx]
        rw [hzero, integral_zero]

/-- Swapping the variables of a real-valued row reverses its input and output
windows in the trace product. -/
def transposeKernel (k : Lp ℂ 2 μ₂) : Lp ℂ 2 μ₂ :=
  Lp.compMeasurePreserving Prod.swap (Measure.measurePreserving_swap
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))) k

/-- On a real-valued row the plain transpose represents the adjoint. -/
theorem integralKernelOperator_transpose_windowKernelLp {X a b : ℝ}
    {r : ℝ × ℝ → ℂ} (hr : Continuous r) (hreal : ∀ z, conj (r z) = r z) :
    (integralKernelOperator volume (transposeKernel (windowKernelLp X a b r hr))).val =
      (windowSynthesis X a b r hr).val.adjoint := by
  let k := windowKernelLp X a b r hr
  let hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  refine integralKernelOperator_eq_adjoint_of_ae volume ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving k hswap,
    hswap.quasiMeasurePreserving.ae ((windowKernel_memLp X a b hr).coeFn_toLp)] with z hz hzr
  change transposeKernel k z = conj (k z.swap)
  change k z.swap = windowKernel X a b r z.swap at hzr
  rw [show transposeKernel k z = k z.swap from hz, hzr]
  by_cases hz' : z.swap ∈ Ioc 0 X ×ˢ Ioc a b <;> simp [windowKernel, hz', hreal]

/-- The trace-class product of a transposed synthesis and a synthesis. In the
finite shell construction the row of the first synthesis is real. -/
def windowPairedProduct (X a b : ℝ) (r s : ℝ × ℝ → ℂ)
    (hr : Continuous r) (hs : Continuous s) : nuclearEndomorphisms ℋ :=
  ⟨(integralKernelOperator volume (transposeKernel (windowKernelLp X a b r hr))).val.comp
      (windowSynthesis X a b s hs).val, nuclear_hilbertSchmidt_comp _ _⟩

/-- The two-window trace identity for a pair of continuous synthesis rows. -/
theorem hilbertTrace_windowPairedProduct {X a b : ℝ} (hX : 0 ≤ X) (hab : a ≤ b)
    {r s : ℝ × ℝ → ℂ} (hr : Continuous r) (hs : Continuous s) :
    hilbertTrace (windowPairedProduct X a b r s hr hs) =
      ∫ x in (0 : ℝ)..X, ∫ t in a..b, r (x, t) * s (x, t) := by
  let W := Ioc 0 X ×ˢ Ioc a b
  have hW : MeasurableSet W := measurableSet_Ioc.prod measurableSet_Ioc
  let kr := windowKernelLp X a b r hr
  let ks := windowKernelLp X a b s hs
  let hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hkr : kr =ᵐ[μ₂] windowKernel X a b r := (windowKernel_memLp X a b hr).coeFn_toLp
  have hks : ks =ᵐ[μ₂] windowKernel X a b s := (windowKernel_memLp X a b hs).coeFn_toLp
  have htrans : (fun z : ℝ × ℝ ↦ transposeKernel kr z.swap) =ᵐ[μ₂] kr := by
    filter_upwards [hswap.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving kr hswap)] with z hz
    change transposeKernel kr z.swap = kr z.swap.swap at hz
    exact hz.trans (congrArg kr (Prod.swap_swap z))
  have hproduct : (fun z : ℝ × ℝ ↦ transposeKernel kr z.swap * ks z) =ᵐ[μ₂]
      W.indicator (fun z ↦ r z * s z) := by
    filter_upwards [hkr, hks, htrans] with z hzR hzS hzT
    change transposeKernel kr z.swap = kr z at hzT
    rw [hzT, hzR, hzS]
    by_cases hz : z ∈ W <;> simp [windowKernel, W, hz]
  have hInt : IntegrableOn (fun z ↦ r z * s z) W μ₂ := by
    apply (integrable_indicator_iff hW).mp
    exact ((windowKernel_memLp X a b hr).integrable_mul
      (windowKernel_memLp X a b hs)).congr (.of_forall fun z ↦ by
        by_cases hz : z ∈ W <;> simp [windowKernel, W, hz])
  change hilbertTrace ⟨(integralKernelOperator volume (transposeKernel kr)).val.comp
    (integralKernelOperator volume ks).val, nuclear_hilbertSchmidt_comp _ _⟩ = _
  rw [hilbertTrace_integralKernelOperator_comp_of_hilbertSchmidt]
  calc
    _ = ∫ z : ℝ × ℝ, transposeKernel kr z.swap * ks z ∂μ₂ := by
      simpa only [Prod.swap_swap] using
        (integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (fun z ↦ transposeKernel kr z * ks z.swap)).symm
    _ = ∫ z in W, r z * s z ∂μ₂ := by rw [integral_congr_ae hproduct, integral_indicator hW]
    _ = _ := by
      rw [intervalIntegral.integral_of_le hX]
      simp only [intervalIntegral.integral_of_le hab]
      have hi : Integrable (fun z ↦ r z * s z)
          ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioc a b))) := by
        rwa [Measure.prod_restrict]
      rw [show W = Ioc 0 X ×ˢ Ioc a b from rfl, ← Measure.prod_restrict, integral_prod _ hi]

/-- Unsmoothened centered cosine synthesis with n boundary shell copies. -/
def finiteShellCosineRow (p : ℝ) (n : ℕ) (z : ℝ × ℝ) : ℂ :=
  ((2 * Real.sqrt (1 - p⁻¹) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range n, (onePrimeCenteredCosine p⁻¹ (p ^ j * z.1) z.2 : ℂ)

/-- Dilation-smoothed synthesis with n boundary shell copies. -/
def finiteShellDilationRow (p : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) (z : ℝ × ℝ) : ℂ :=
  (2 * Real.sqrt (1 - p⁻¹)) • ∑ k ∈ Finset.range n, onePrimeDilationRow p g (p ^ k * z.1) z.2

/-- The unwindowed centered cosine row is jointly continuous. -/
theorem centeredCosine_continuous (a : ℝ) :
    Continuous (fun z : ℝ × ℝ ↦ onePrimeCenteredCosine a z.1 z.2) := by
  have h : Continuous (fun u : ℝ ↦ ∫ t in a..1, Real.cos (2 * Real.pi * u * t)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun z : ℝ × ℝ ↦ Real.cos (2 * Real.pi * z.1 * z.2))
    fun_prop
  unfold onePrimeCenteredCosine
  exact (show Continuous (fun z : ℝ × ℝ ↦ Real.cos (2 * Real.pi * z.1 * z.2)) by fun_prop).sub
    (continuous_const.mul (h.comp continuous_fst))

/-- The unwindowed dilation-smoothed row is jointly continuous. -/
theorem dilationRow_continuous (p : ℝ) (g : 𝓢(ℝ, ℂ)) :
    Continuous (fun z : ℝ × ℝ ↦ onePrimeDilationRow p g z.1 z.2) := by
  have h : Continuous (fun u : ℝ ↦ ∫ t in p⁻¹..1, g (u * t)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact g.continuous.comp (continuous_fst.mul continuous_snd)
  unfold onePrimeDilationRow
  exact (g.continuous.comp (continuous_fst.mul continuous_snd)).sub
    ((show Continuous (fun _ : ℝ × ℝ ↦ ((1 - p⁻¹)⁻¹ : ℝ)) from continuous_const).smul
      (h.comp continuous_fst))

/-- Finite centered cosine rows are jointly continuous before windowing. -/
theorem continuous_finiteShellCosineRow (p : ℝ) (n : ℕ) :
    Continuous (finiteShellCosineRow p n) :=
  continuous_const.mul (continuous_finsetSum _ fun j _ ↦ Complex.continuous_ofReal.comp
    ((centeredCosine_continuous p⁻¹).comp
      (((continuous_const (y := p ^ j)).mul continuous_fst).prodMk continuous_snd)))

/-- Finite smoothed rows are jointly continuous before windowing. -/
theorem continuous_finiteShellDilationRow (p : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    Continuous (finiteShellDilationRow p g n) :=
  (show Continuous (fun _ : ℝ × ℝ ↦ (2 * Real.sqrt (1 - p⁻¹) : ℝ)) from continuous_const).smul
    (continuous_finsetSum _ fun k _ ↦
      (dilationRow_continuous p g).comp
        (((continuous_const (y := p ^ k)).mul continuous_fst).prodMk continuous_snd))

/-- The boundary-cell contribution to the finite one-prime synthesis product. -/
def finiteExteriorProduct (p X : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) : nuclearEndomorphisms ℋ :=
  windowPairedProduct X p⁻¹ 1 (finiteShellCosineRow p n) (finiteShellDilationRow p g n)
    (continuous_finiteShellCosineRow p n) (continuous_finiteShellDilationRow p g n)

/-- The exterior trace product uses the adjoint of the unsmoothed synthesis. -/
theorem finiteExteriorProduct_val (p X : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    (finiteExteriorProduct p X g n).val =
      (windowSynthesis X p⁻¹ 1 (finiteShellCosineRow p n)
        (continuous_finiteShellCosineRow p n)).val.adjoint *
      (windowSynthesis X p⁻¹ 1 (finiteShellDilationRow p g n)
        (continuous_finiteShellDilationRow p g n)).val := by
  have hreal (z : ℝ × ℝ) : conj (finiteShellCosineRow p n z) = finiteShellCosineRow p n z := by
    simp only [finiteShellCosineRow, map_mul, map_sum, Complex.conj_ofReal]
  change (integralKernelOperator volume
      (transposeKernel (windowKernelLp X p⁻¹ 1 _ (continuous_finiteShellCosineRow p n)))).val.comp
      _ = _
  rw [integralKernelOperator_transpose_windowKernelLp _ hreal]
  rfl

/-- The one-sided exterior density with both shell indices truncated before n. -/
def finiteExteriorDensity (p : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
    Isolated.onePrimeLowerCutoffShellKernel p g (p ^ j * x) (p ^ k * x)

private theorem continuous_finiteExteriorDensity (p : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    Continuous (finiteExteriorDensity p g n) := by
  let K (j k : ℕ) (x : ℝ) := Isolated.onePrimeLowerCutoffShellKernel p g (p ^ j * x) (p ^ k * x)
  have hK (j k : ℕ) : Continuous (K j k) := by
    have hj : Continuous (fun x : ℝ ↦ p ^ j * x) := continuous_const.mul continuous_id
    have hk : Continuous (fun x : ℝ ↦ p ^ k * x) := continuous_const.mul continuous_id
    simpa only [K, Function.uncurry_def, Function.comp_def] using
      (Isolated.continuous_onePrimeLowerCutoffShellKernel p g).comp (hj.prodMk hk)
  change Continuous (fun x ↦ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, K j k x)
  exact continuous_finsetSum (Finset.range n) fun j _ ↦
    continuous_finsetSum (Finset.range n) fun k _ ↦ hK j k

/-- Paper: Theorem 12.4.1.1, Step III, p. 517. At a finite one-prime shell truncation, the
boundary-cell trace is the integral of the finite paired-shell density.
Reconstruction: The finite model uses the centered cosine and the smoothed synthesis
on a window in ordinary additive coordinates. -/
theorem hilbertTrace_finiteExteriorProduct {p X : ℝ} (hp : 1 < p) (hX : 0 ≤ X)
    (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    hilbertTrace (finiteExteriorProduct p X g n) = ∫ x in (0 : ℝ)..X, finiteExteriorDensity p g n x := by
  have h₁ : p⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hp).le
  unfold finiteExteriorProduct
  rw [hilbertTrace_windowPairedProduct hX h₁]
  apply intervalIntegral.integral_congr
  intro x _
  let w : ℝ := 2 * Real.sqrt (1 - p⁻¹)
  let c (j : ℕ) (t : ℝ) := (onePrimeCenteredCosine p⁻¹ (p ^ j * x) t : ℂ)
  let d (k : ℕ) (t : ℝ) := onePrimeDilationRow p g (p ^ k * x) t
  have hw : w * w = 4 * (1 - p⁻¹) := by
    dsimp only [w]
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr h₁)]
  have hc (j : ℕ) : Continuous (c j) := Complex.continuous_ofReal.comp
    ((centeredCosine_continuous p⁻¹).comp (continuous_const.prodMk continuous_id))
  have hd (k : ℕ) : Continuous (d k) :=
    (dilationRow_continuous p g).comp (continuous_const.prodMk continuous_id)
  have hab (j k : ℕ) : IntervalIntegrable (fun t ↦ c j t * d k t) volume p⁻¹ 1 :=
    ((hc j).mul (hd k)).intervalIntegrable _ _
  let scale : ℂ := ↑(4 * (1 - p⁻¹))
  have hs (j : ℕ) : IntervalIntegrable
      (fun t ↦ ∑ k ∈ Finset.range n, scale * (c j t * d k t)) volume p⁻¹ 1 :=
    (continuous_finsetSum _ fun k _ ↦ (continuous_const.mul ((hc j).mul (hd k)))).intervalIntegrable _ _
  change (∫ t in p⁻¹..1, ((w : ℂ) * ∑ j ∈ Finset.range n, c j t) *
    (w • ∑ k ∈ Finset.range n, d k t)) = _
  simp_rw [Complex.real_smul, mul_mul_mul_comm (w : ℂ), ← Complex.ofReal_mul, hw,
    Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hs j)]
  unfold finiteExteriorDensity Isolated.onePrimeLowerCutoffShellKernel
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦ (hab j k).const_mul scale)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul]
  simp only [c, d, Complex.real_smul, scale]

/-- The low-band synthesis product, on its interval disjoint from the boundary cell. -/
def finiteLowProduct (p X : ℝ) (g : 𝓢(ℝ, ℂ)) : nuclearEndomorphisms ℋ :=
  windowPairedProduct X 0 p⁻¹
    (fun z ↦ ((2 * Real.cos (2 * Real.pi * z.1 * z.2) : ℝ) : ℂ))
    (fun z ↦ (2 : ℝ) • g (z.1 * z.2))
    (by fun_prop) ((g.continuous.comp (continuous_fst.mul continuous_snd)).const_smul (2 : ℝ))

/-- The low-band product has exactly the ordinary low-band density. -/
theorem hilbertTrace_finiteLowProduct {p X : ℝ} (hp : 1 < p) (hX : 0 ≤ X)
    (g : 𝓢(ℝ, ℂ)) :
    hilbertTrace (finiteLowProduct p X g) = ∫ x in (0 : ℝ)..X, onePrimeLowDensity p g x := by
  unfold finiteLowProduct
  rw [hilbertTrace_windowPairedProduct hX (inv_nonneg.mpr (zero_lt_one.trans hp).le)]
  apply intervalIntegral.integral_congr
  intro x _
  unfold onePrimeLowDensity
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The sum of the two diagonal blocks of the finite one-prime compression. -/
def finiteOnePrimeProduct (p X : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) : nuclearEndomorphisms ℋ :=
  finiteLowProduct p X g + finiteExteriorProduct p X g n

/-- Paper: Theorem 12.4.1.1, Step III, p. 517. The trace of the finite
one-prime model is the sum of the low-band and finite exterior integrals. -/
theorem hilbertTrace_finiteOnePrimeProduct {p X : ℝ} (hp : 1 < p) (hX : 0 ≤ X)
    (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    hilbertTrace (finiteOnePrimeProduct p X g n) =
      ∫ x in (0 : ℝ)..X, onePrimeLowDensity p g x + finiteExteriorDensity p g n x := by
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := ℋ)
  unfold finiteOnePrimeProduct
  rw [← htr, map_add, htr, htr, hilbertTrace_finiteLowProduct hp hX,
    hilbertTrace_finiteExteriorProduct hp hX]
  have hlow : Continuous (onePrimeLowDensity p g) := by
    unfold onePrimeLowDensity
    have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun x t : ℝ ↦ Real.cos (2 * Real.pi * x * t) • g (x * t))
      ((show Continuous (fun z : ℝ × ℝ ↦ Real.cos (2 * Real.pi * z.1 * z.2)) by fun_prop).smul
        (g.continuous.comp (continuous_fst.mul continuous_snd))) 0 p⁻¹
    exact hi.const_smul (4 : ℝ)
  exact (intervalIntegral.integral_add (hlow.intervalIntegrable _ _)
    ((continuous_finiteExteriorDensity p g n).intervalIntegrable _ _)).symm

private theorem finiteExteriorDensity_tendsto_and_bound {p : ℝ} (hp : 1 < p)
    (g : 𝓢(ℝ, ℂ)) (hg : Function.Even g) :
    ∃ C : ℝ, ∀ x > 0,
      Tendsto (fun n ↦ finiteExteriorDensity p g n x) atTop
        (𝓝 (exteriorDensity p (Isolated.onePrimeLowerCutoffShellKernel p g) x)) ∧
      ∀ n : ℕ, ‖finiteExteriorDensity p g n x‖ ≤ C := by
  obtain ⟨U, hU, henvelope⟩ := exists_shellEnvelope_nat_sum_bound hp
  obtain ⟨M, hM, hK⟩ := Isolated.onePrimeLowerCutoffShellKernel_bound hp g hg
  refine ⟨M * U * U, ?_⟩
  intro x hx
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let w : ℕ → ℝ := fun j ↦ shellEnvelope (p ^ j * x)
  let K : ℕ × ℕ → ℂ := fun q ↦
    Isolated.onePrimeLowerCutoffShellKernel p g (p ^ q.1 * x) (p ^ q.2 * x)
  obtain ⟨hs, hw⟩ := henvelope x hx
  have hw₀ (j : ℕ) : 0 ≤ w j := le_min (sq_nonneg _) (inv_nonneg.mpr (by positivity))
  have hKb (q : ℕ × ℕ) : ‖K q‖ ≤ M * (w q.1 * w q.2) := by
    rw [← mul_assoc]
    exact hK _ _ (by positivity) (by positivity)
  have hsum₀ : Summable (fun q : ℕ × ℕ ↦ ‖K q‖) :=
    ((hs.mul_of_nonneg hs hw₀ hw₀).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hKb
  have hsum : Summable K := hsum₀.of_norm
  have hdecomp : (∑' q, K q) =
      exteriorDensity p (Isolated.onePrimeLowerCutoffShellKernel p g) x :=
    hsum.tsum_prod' fun j ↦ (hs.mul_left (M * w j)).of_norm_bounded
      (fun k ↦ by simpa only [mul_assoc] using hKb (j, k))
  have hrect : Tendsto (fun n : ℕ ↦ Finset.range n ×ˢ Finset.range n) atTop atTop :=
    tendsto_finsetProd_atTop.comp (tendsto_atTop_diagonal.comp tendsto_finset_range)
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [← hdecomp]
    apply (hsum.hasSum.comp hrect).congr
    intro n
    exact Finset.sum_product (Finset.range n) (Finset.range n) K
  · let r := Finset.range n
    have hr : (∑ j ∈ r, w j) ≤ U := (hs.sum_le_tsum r fun j _ ↦ hw₀ j).trans hw
    have hr₀ : 0 ≤ ∑ j ∈ r, w j := Finset.sum_nonneg fun j _ ↦ hw₀ j
    change ‖∑ j ∈ r, ∑ k ∈ r, K (j, k)‖ ≤ _
    rw [← Finset.sum_product]
    calc
      _ ≤ ∑ q ∈ r ×ˢ r, ‖K q‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ r ×ˢ r, M * (w q.1 * w q.2) := Finset.sum_le_sum fun q _ ↦ hKb q
      _ = M * (∑ j ∈ r, w j) * ∑ k ∈ r, w k := by
        rw [Finset.sum_product]
        simp only [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hr hM) hr hr₀ (mul_nonneg hM hU)

/-- The finite model traces tend to the two densities integrated over the
spatial floor. This uses the positive-shell majorant before integration. -/
theorem tendsto_hilbertTrace_finiteOnePrimeProduct {p X : ℝ} (hp : 1 < p) (hX : 0 ≤ X)
    (g : 𝓢(ℝ, ℂ)) (hg : Function.Even g) :
    Tendsto (fun n ↦ hilbertTrace (finiteOnePrimeProduct p X g n)) atTop
      (𝓝 (Isolated.onePrimeLowerCutoffScalar p g X)) := by
  obtain ⟨C, hb⟩ := finiteExteriorDensity_tendsto_and_bound hp g hg
  have hlow := (onePrimeLowDensity_bounds hp g hg).1
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X)).exists_bound_of_continuousOn hlow.continuousOn
  simp only [hilbertTrace_finiteOnePrimeProduct hp hX, Isolated.onePrimeLowerCutoffScalar]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L + C)
  · exact .of_forall fun n ↦ (hlow.add (continuous_finiteExteriorDensity p g n)).aestronglyMeasurable
  · exact .of_forall fun n ↦ .of_forall fun x hx ↦ by
      rw [uIoc_of_le hX] at hx
      exact (norm_add_le _ _).trans
        (add_le_add (hL x (Ioc_subset_Icc_self hx)) ((hb x hx.1).2 n))
  · exact intervalIntegrable_const
  · exact .of_forall fun x hx ↦ by
      rw [uIoc_of_le hX] at hx
      exact tendsto_const_nhds.add (hb x hx.1).1

end RiemannMasullo.OnePrimePW
