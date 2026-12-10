module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box
import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Trace
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Dilation

/-! # The convolution in one packet

Masullo, (11.2.2.12), p. 491, and (11.3.1.4), p. 494, as used on p. 496.

The test Mellin transform is the Mellin transform of a compactly supported smooth logarithmic
profile `b` (`nuclearityTestMellin_eq_mellin_profile`). Its `l`th derivative is the Mellin
transform of the profile `x ^ l b(x)`, and on a vertical line that is the Fourier transform of a
Schwartz function, so it decays faster than every power of the height.

By `adelePolar_forwardDilation` the convolution by a test supported at norms `≥ 1` is, on the
closed box `𝓗`, the integral of the dilation operators `T y`, `y ≥ 0`, against a weight `ψ`
whose moments are the derivatives of the test Mellin transform `M` at `i t - 1/2`. The jets of
`T y x` are `e^{ity}` times the binomial unipotent matrix applied to the jets of `x`, so the
jet coordinates of the convolution form the triangular combination
`B (t, n) = ∑_{i ≤ n} C(n, i) M^{(n - i)}(i t - 1/2) a (t, i)`. These decay rapidly in `t`, so
the rank-one kernels `B j ⊗ u (v j)` converge in trace norm. The limit `R` maps into `𝓗`,
kills `𝓓`, and agrees with the convolution modulo `𝓓` by totality of the coordinates; its trace
is the sum of the diagonal entries `B j (u (v j)) = M (i t_j - 1/2)`.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal SchwartzMap

set_option quotPrecheck false

namespace RiemannMasullo

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

section StageBasisConvolution

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "L" => logIdeleClassNorm F
local notation "P₀" => adelePolarSubspace F
local notation "B(" S ")" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "above(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "𝒟" => BruhatCompactSupport C𝔽
local notation "Strip(" α ", " s ")" => CompactIntervalSobolev μ𝔽 L (-α) α s
local notation "conv(" hα ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (neg_nonpos.mpr hα |>.trans hα) hs φ
/-- The orbital jet of a polar test (its undepleted coordinate). -/
local notation "jet(" χ ", " t ", " k ", " f ")" =>
  ∫ g, homogeneousAdelicTheta (ContinuousMonoidHom.comp χ res) (f : P₀).val g * spectralZeroJet χ 0 t k g ∂μ𝔽
/-- The homogeneous theta class of a polar test. -/
local notation "θq(" χ ")" =>
  ((homogeneousAdelicThetaLinearMap F (ContinuousMonoidHom.comp χ res)).domRestrict P₀).ker.mkQ
/-- The theta denominator of one prime packet, pulled back to the polar tests. -/
local notation "Den(" χ ", " p ")" =>
  ((divisorialThetaStage (ContinuousMonoidHom.comp χ res) above(p)).comap θq(χ) : Submodule ℂ P₀)

/-! ## The convolution in one packet -/

/-- A compactly supported continuous logarithmic profile vanishes outside a band of `log t`. -/
private theorem logProfile_eventually_zero {c : ℝ → ℂ} (hcs : HasCompactSupport c) :
    ∃ R : ℝ, ∀ x : ℝ, R < |x| → c x = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hcs.isCompact.isBounded
  refine ⟨R, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
  have := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  linarith

/-- The Mellin transform of a compactly supported continuous logarithmic profile is entire, and
its derivative is the Mellin transform of the profile multiplied by `log t`. -/
private theorem mellin_logProfile_hasDerivAt {c : ℝ → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) (s : ℂ) :
    HasDerivAt (mellin (fun t : ℝ ↦ c (Real.log t)))
      (mellin (fun t : ℝ ↦ (Real.log t : ℂ) * c (Real.log t)) s) s := by
  obtain ⟨R, hR⟩ := logProfile_eventually_zero hcs
  have hloc : LocallyIntegrableOn (fun t : ℝ ↦ c (Real.log t)) (Ioi 0) volume :=
    (hc.comp_continuousOn (Real.continuousOn_log.mono
      (fun x hx ↦ ne_of_gt hx))).locallyIntegrableOn measurableSet_Ioi
  have htop : (fun t : ℝ ↦ c (Real.log t)) =O[atTop] (· ^ (-(s.re + 1))) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [eventually_gt_atTop (Real.exp R)] with t ht
    have hpos : 0 < t := (Real.exp_pos R).trans ht
    have hlog : R < Real.log t := by rw [Real.lt_log_iff_exp_lt hpos]; exact ht
    rw [hR _ (hlog.trans_le (le_abs_self _)), norm_zero, zero_mul]
  have hbot : (fun t : ℝ ↦ c (Real.log t)) =O[𝓝[>] 0] (· ^ (-(s.re - 1))) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-R))] with t ht
    have hlog : Real.log t < -R := by rw [Real.log_lt_iff_lt_exp ht.1]; exact ht.2
    rw [hR _ ((by linarith : R < -Real.log t).trans_le (neg_le_abs _)), norm_zero, zero_mul]
  have h := (mellin_hasDerivAt_of_isBigO_rpow hloc htop (by linarith) hbot (by linarith)).2
  convert h using 2

/-- The `l`th derivative of the Mellin transform of a compactly supported continuous logarithmic
profile is the Mellin transform of the profile multiplied by `(log t) ^ l`. -/
private theorem iteratedDeriv_mellin_logProfile {c : ℝ → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) (l : ℕ) :
    iteratedDeriv l (mellin (fun t : ℝ ↦ c (Real.log t))) =
      mellin (fun t : ℝ ↦ (Real.log t : ℂ) ^ l * c (Real.log t)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have hcl : Continuous fun x : ℝ ↦ (x : ℂ) ^ l * c x :=
      (Complex.continuous_ofReal.pow l).mul hc
    rw [(mellin_logProfile_hasDerivAt hcl hcs.mul_left s).deriv]
    congr 1
    funext t
    ring

open scoped ContDiff in
/-- On a vertical line, the Mellin transform of a compactly supported smooth logarithmic
profile decays faster than every power of the height. -/
private theorem mellin_logProfile_rapidDecay {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c)
    (hcs : HasCompactSupport c) (σ : ℝ) (M : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, (1 + |t|) ^ M *
      ‖mellin (fun t : ℝ ↦ c (Real.log t)) ((t : ℂ) * Complex.I + σ)‖ ≤ C := by
  let g : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap hc
  have hW : ∀ r ∈ Icc (σ - 1) (σ + 1), ∃ w : 𝓢(ℝ, ℂ), ∀ x : ℝ,
      w x = (Real.exp (r * x) : ℂ) * g x := by
    intro r _
    let v := fun x : ℝ ↦ (Real.exp (r * x) : ℂ) * c x
    have hv : ContDiff ℝ ∞ v :=
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul
        hc
    have hvc : HasCompactSupport v := hcs.mul_left
    exact ⟨hvc.toSchwartzMap hv, fun _ ↦ rfl⟩
  obtain ⟨h, hh⟩ := exists_schwartz_verticalTrace_mellin_of_weighted_schwartz g (σ - 1) (σ + 1)
    (by linarith) hW σ ⟨by linarith, by linarith⟩
  refine ⟨2 ^ M * (Finset.Iic (M, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) h,
    fun t ↦ ?_⟩
  have hb := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M, 0)) le_rfl le_rfl h t
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
  have e : h t = mellin (fun t : ℝ ↦ c (Real.log t)) ((t : ℂ) * Complex.I + σ) := by
    rw [hh, add_comm]
    rfl
  rwa [← e]

open scoped ContDiff in
/-- Paper: Equation (7.4.1.1), p. 366. On every vertical line the derivatives of the Mellin
transform of a compactly supported Bruhat test decay faster than every power of the height.
Reconstruction: the Mellin transform is that of a compactly supported smooth logarithmic
profile (`nuclearityTestMellin_eq_mellin_profile`), so on a vertical line it is the Fourier
transform of a Schwartz function. -/
theorem nuclearityTestMellin_iteratedDeriv_rapidDecay (χ : PontryaginDual C𝔽) (φ : 𝒟) (σ : ℝ)
    (l M : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, (1 + |t|) ^ M *
      ‖iteratedDeriv l (nuclearityTestMellin χ φ) ((t : ℂ) * Complex.I + σ)‖ ≤ C := by
  obtain ⟨b, hbc, hb⟩ := nuclearityTestMellin_eq_mellin_profile χ φ
  have hfun : nuclearityTestMellin χ φ = mellin (fun t : ℝ ↦ b (Real.log t)) := funext hb
  rw [hfun, iteratedDeriv_mellin_logProfile b.continuous hbc l]
  have hcd : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ) ^ l * b x) :=
    (Complex.ofRealCLM.contDiff.pow l).mul (b.smooth _)
  exact mellin_logProfile_rapidDecay (c := fun x : ℝ ↦ (x : ℂ) ^ l * b x) hcd hbc.mul_left σ M

/-- Pure Hilbert space form of clause 4. Let `a j` be coordinates biorthogonal to vectors `e j`
of a closed subspace `𝓗`, total on `𝓗` modulo `𝓓`, and let `A` preserve `𝓗`. If the
functionals `B j` vanish on `𝓓`, agree on `𝓗` with `a j ∘ A`, and the rank-one costs
`‖B j‖ ‖e j‖` are summably dominated, then the rank-one kernels `B j ⊗ e j` converge in trace
norm to an operator `R` that maps into `𝓗`, kills `𝓓`, agrees with `A` on `𝓗` modulo `𝓓`, and
has trace `∑ B j (e j)`. -/
private theorem packetConvolution_of_coordinates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {J : Type*} (𝓗 𝓓 : Submodule ℂ H)
    (h𝓗 : IsClosed (𝓗 : Set H)) (a B : J → StrongDual ℂ H) (e : J → H) (A : H → H)
    (lam : J → ℂ) (w : J → ℝ) (hw : Summable w)
    (hbi1 : ∀ j, a j (e j) = 1) (hbi0 : ∀ i j, i ≠ j → a i (e j) = 0)
    (he : ∀ j, e j ∈ 𝓗) (hB𝓓 : ∀ j, ∀ x ∈ 𝓓, B j x = 0)
    (hBA : ∀ j, ∀ x ∈ 𝓗, B j x = a j (A x)) (hA𝓗 : ∀ x ∈ 𝓗, A x ∈ 𝓗)
    (htot : ∀ x ∈ 𝓗, (∀ j, a j x = 0) → x ∈ 𝓓)
    (hBw : ∀ j, ‖B j‖ * ‖e j‖ ≤ w j) (hlam : ∀ j, B j (e j) = lam j) :
    ∃ R : nuclearEndomorphisms H,
      Tendsto (fun I : Finset J ↦ traceNorm (R - ∑ j ∈ I,
        (⟨(B j).smulRight (e j), smulRight_mem_nuclearEndomorphisms _ _⟩ :
          nuclearEndomorphisms H))) atTop (𝓝 0) ∧
      (∀ x, R.val x ∈ 𝓗) ∧ (∀ x ∈ 𝓓, R.val x = 0) ∧
      (∀ x ∈ 𝓗, R.val x - A x ∈ 𝓓) ∧ HasSum lam (hilbertTrace R) := by
  classical
  let Rk (j : J) : nuclearEndomorphisms H :=
    ⟨(B j).smulRight (e j), smulRight_mem_nuclearEndomorphisms _ _⟩
  have hRk (j : J) : traceNorm (Rk j) ≤ w j := by
    rw [traceNorm_smulRight]
    exact hBw j
  have hsum : Summable (fun j ↦ (Rk j).val) :=
    Summable.of_norm_bounded hw fun j ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact hBw j
  have hHas := hsum.hasSum
  obtain ⟨hT, hK, -, hlim⟩ := traceNorm_tendsto_of_hasSum_subseries Rk _ hHas w hw hRk
    (fun I : Finset J ↦ (I : Set J)) atTop
    (fun i ↦ Filter.eventually_atTop.mpr ⟨{i}, fun I hI ↦ hI (Finset.mem_singleton_self i)⟩)
  let R : nuclearEndomorphisms H := ⟨_, hT⟩
  have hKI (I : Finset J) : (⟨_, hK I⟩ : nuclearEndomorphisms H) = ∑ j ∈ I, Rk j := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact Finset.tsum_subtype I (fun i ↦ (Rk i).val)
  have hlim' : Tendsto (fun I : Finset J ↦ traceNorm (R - ∑ j ∈ I, Rk j)) atTop (𝓝 0) := by
    refine hlim.congr fun I ↦ ?_
    rw [hKI]
  have hRx (x : H) : HasSum (fun j ↦ B j x • e j) (R.val x) :=
    (ContinuousLinearMap.apply ℂ H x).hasSum hHas
  have hR𝓗 (x : H) : R.val x ∈ 𝓗 :=
    h𝓗.mem_of_tendsto (hRx x) (Eventually.of_forall fun I ↦
      𝓗.sum_mem fun j _ ↦ 𝓗.smul_mem _ (he j))
  have hlamsum : Summable lam := by
    refine Summable.of_norm_bounded hw fun j ↦ ?_
    rw [← hlam]
    exact ((B j).le_opNorm (e j)).trans (hBw j)
  refine ⟨R, hlim', hR𝓗, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have h0 : HasSum (fun j ↦ B j x • e j) 0 := by
      simpa only [hB𝓓 _ x hx, zero_smul] using (hasSum_zero : HasSum (fun _ : J ↦ (0 : H)) 0)
    exact (hRx x).unique h0
  · apply htot _ (𝓗.sub_mem (hR𝓗 x) (hA𝓗 x hx))
    intro k
    have hak : HasSum (fun j ↦ B j x * a k (e j)) (a k (R.val x)) := by
      simpa only [map_smul, smul_eq_mul] using (a k).hasSum (hRx x)
    have hsingle : HasSum (fun j ↦ B j x * a k (e j)) (B k x) := by
      have h := hasSum_single (f := fun j ↦ B j x * a k (e j)) k fun j hj ↦ by
        rw [hbi0 k j (Ne.symm hj), mul_zero]
      simpa only [hbi1, mul_one] using h
    rw [map_sub, hak.unique hsingle, hBA k x hx, sub_self]
  · obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
    have hfin (I : Finset J) : hilbertTrace (∑ j ∈ I, Rk j) = ∑ j ∈ I, lam j := by
      rw [← htr, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [htr]
      exact (hilbertTrace_smulRight (B j) (e j)).trans (hlam j)
    have hconv : Tendsto (fun I : Finset J ↦ ∑ j ∈ I, lam j) atTop (𝓝 (hilbertTrace R)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun I ↦ ?_) hlim'
      have hsub : hilbertTrace R - hilbertTrace (∑ j ∈ I, Rk j) =
          hilbertTrace (R - ∑ j ∈ I, Rk j) := by
        rw [← htr, ← htr, ← htr]
        exact (tr.map_sub _ _).symm
      rw [norm_sub_rev, ← hfin, hsub]
      exact norm_hilbertTrace_le _
    rw [tendsto_nhds_unique hconv hlamsum.hasSum]
    exact hlamsum.hasSum

/-- The derivatives of order `< r` of the test Mellin transform on the line `Re = -1/2` have a
common rapid-decay constant. -/
private theorem packetConvolution_mellinBound (χ : PontryaginDual C𝔽) (φ : 𝒟) (K r : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ l < r, ∀ t : ℝ, (1 + |t|) ^ K *
      ‖iteratedDeriv l (nuclearityTestMellin χ φ) ((t : ℂ) * Complex.I - 1 / 2)‖ ≤ D := by
  induction r with
  | zero => exact ⟨0, le_rfl, fun l hl ↦ absurd hl (Nat.not_lt_zero l)⟩
  | succ r ih =>
    obtain ⟨D, hD0, hD⟩ := ih
    obtain ⟨D', hD'⟩ := nuclearityTestMellin_iteratedDeriv_rapidDecay χ φ (-(1 / 2)) r K
    refine ⟨max D D', le_max_of_le_left hD0, fun l hl t ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
    · exact (hD l hl t).trans (le_max_left _ _)
    · have e : (t : ℂ) * Complex.I - 1 / 2 = (t : ℂ) * Complex.I + ((-(1 / 2) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e]
      exact (hD' t).trans (le_max_right _ _)

/-- Clause 4 from dilations, in a Hilbert space. Let the coordinates `a j`, indexed by jets
`(t, n)`, `n < m t`, be biorthogonal to vectors `e j` of a subspace `S₀`, total on its closure
modulo `𝓓`, and vanish on `𝓓`. Let operators `T y`, `y ≥ 0`, keep `S₀` and act on the
coordinates of `S₀` by `e^{ity}` times the binomial unipotent matrix, and let `A` be the
integral of the `T y` against a weight `ψ` on `[0, ∞)` whose moments are `M l t`. If the `M l`,
`l < r`, decay like `(1 + |t|)^{-(N + 2)}`, then the triangular functionals
`B (t, n) = ∑_{i ≤ n} C(n, i) M (n - i) t a (t, i)` are the coordinates of `A` on the closure of
`S₀`, and the rank-one kernels `B j ⊗ e j` converge in trace norm to an operator with the
properties of clause 4 and trace `∑ M₀ t_j`, where `M₀ = M 0`. -/
private theorem packetConvolution_of_dilations {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (m : ℝ → ℕ) (r : ℕ)
    (hr : ∀ j : {j : ℝ × ℕ // j.2 < m j.1}, j.val.2 < r) (S₀ 𝓓 : Submodule ℂ H)
    (a : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ H) (e : {j : ℝ × ℕ // j.2 < m j.1} → H)
    (C : ℝ) (N : ℕ) (haC : ∀ j, ‖a j‖ ≤ C) (heC : ∀ j, ‖e j‖ ≤ C * (1 + |j.val.1|) ^ N)
    (hsum : Summable fun j : {j : ℝ × ℕ // j.2 < m j.1} ↦ ((1 + |j.val.1|) ^ 2)⁻¹)
    (hbi1 : ∀ j, a j (e j) = 1) (hbi0 : ∀ i j, i ≠ j → a i (e j) = 0) (he : ∀ j, e j ∈ S₀)
    (ha𝓓 : ∀ j, ∀ x ∈ 𝓓, a j x = 0)
    (htot : ∀ x ∈ S₀.topologicalClosure, (∀ j, a j x = 0) → x ∈ 𝓓)
    (T : ℝ → H →L[ℂ] H) (hTc : ∀ x, Continuous fun y ↦ T y x)
    (hTS : ∀ y, 0 ≤ y → ∀ z ∈ S₀, T y z ∈ S₀)
    (hjet : ∀ (j : {j : ℝ × ℕ // j.2 < m j.1}) (y : ℝ), 0 ≤ y → ∀ z ∈ S₀,
      a j (T y z) = Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) *
        ∑ i ∈ Finset.range (j.val.2 + 1), (j.val.2.choose i : ℂ) * (y : ℂ) ^ (j.val.2 - i) *
          (if h : i < m j.val.1 then a ⟨(j.val.1, i), h⟩ z else 0))
    (ψ : ℝ → ℂ) (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) (hψpos : tsupport ψ ⊆ Ici 0)
    (A : H → H) (hA : ∀ x ∈ S₀.topologicalClosure, A x = ∫ y, ψ y • T y x)
    (M : ℕ → ℝ → ℂ) (hmom : ∀ (t : ℝ) (l : ℕ),
      ∫ y, ψ y * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) * (y : ℂ) ^ l = M l t)
    (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ l < r, ∀ t : ℝ, (1 + |t|) ^ (N + 2) * ‖M l t‖ ≤ D)
    (M₀ : ℝ → ℂ) (hM₀ : ∀ t, M 0 t = M₀ t) :
    ∃ (B : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ H) (R : nuclearEndomorphisms H),
      (∀ j, ∀ x ∈ S₀.topologicalClosure, B j x = a j (A x)) ∧
      Tendsto (fun I : Finset {j : ℝ × ℕ // j.2 < m j.1} ↦ traceNorm (R - ∑ j ∈ I,
        (⟨(B j).smulRight (e j), smulRight_mem_nuclearEndomorphisms _ _⟩ :
          nuclearEndomorphisms H))) atTop (𝓝 0) ∧
      (∀ x, R.val x ∈ S₀.topologicalClosure) ∧ (∀ x ∈ 𝓓, R.val x = 0) ∧
      (∀ x ∈ S₀.topologicalClosure, A x ∈ S₀.topologicalClosure) ∧
      (∀ x ∈ S₀.topologicalClosure, R.val x - A x ∈ 𝓓) ∧
      HasSum (fun j : {j : ℝ × ℕ // j.2 < m j.1} ↦ M₀ j.val.1) (hilbertTrace R) := by
  -- The coordinates extended by zero to all pairs `(t, i)`.
  obtain ⟨ab, hab, hab0⟩ : ∃ ab : ℝ → ℕ → StrongDual ℂ H,
      (∀ t i (h : i < m t), ab t i = a ⟨(t, i), h⟩) ∧ ∀ t i, ¬ i < m t → ab t i = 0 :=
    ⟨fun t i ↦ if h : i < m t then a ⟨(t, i), h⟩ else 0, fun _ _ h ↦ dite_eq_left h,
      fun _ _ h ↦ dite_eq_right h⟩
  have habd (t : ℝ) (i : ℕ) (z : H) :
      (if h : i < m t then a ⟨(t, i), h⟩ z else 0) = ab t i z := by
    by_cases h : i < m t
    · rw [dite_eq_left h, hab t i h]
    · rw [dite_eq_right h, hab0 t i h]
      rfl
  have hlow (j : {j : ℝ × ℕ // j.2 < m j.1}) {i : ℕ} (hi : i ∈ Finset.range (j.val.2 + 1)) :
      i < m j.val.1 :=
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt j.property
  -- The triangular coordinates of `A`.
  obtain ⟨B, hBdef⟩ : ∃ B : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ H, ∀ j,
      B j = ∑ i ∈ Finset.range (j.val.2 + 1),
        ((j.val.2.choose i : ℂ) * M (j.val.2 - i) j.val.1) • ab j.val.1 i := ⟨_, fun _ ↦ rfl⟩
  have hBapply (j : {j : ℝ × ℕ // j.2 < m j.1}) (x : H) :
      B j x = ∑ i ∈ Finset.range (j.val.2 + 1),
        (j.val.2.choose i : ℂ) * M (j.val.2 - i) j.val.1 * ab j.val.1 i x := by
    rw [hBdef, FunLike.coe_sum, Finset.sum_apply]
    rfl
  -- The closure of `S₀`.
  have h𝓗cl : IsClosed (S₀.topologicalClosure : Set H) := Submodule.isClosed_topologicalClosure _
  have hcl (x : H) (hx : x ∈ S₀.topologicalClosure) : x ∈ closure (S₀ : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hx
  have hψneg (y : ℝ) (hy : y < 0) : ψ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (not_le.mpr hy) (hψpos h)
  have hT𝓗 (y : ℝ) (hy : 0 ≤ y) (x : H) (hx : x ∈ S₀.topologicalClosure) :
      T y x ∈ S₀.topologicalClosure := by
    have h := map_mem_closure (T y).continuous (hcl x hx) (fun z hz ↦ hTS y hy z hz)
    rw [← Submodule.topologicalClosure_coe] at h
    exact h
  -- The coordinates of `T y x`, `y ≥ 0`, on the closure.
  have hjetT (j : {j : ℝ × ℕ // j.2 < m j.1}) (y : ℝ) (hy : 0 ≤ y) (x : H)
      (hx : x ∈ S₀.topologicalClosure) : a j (T y x) =
        Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) * ∑ i ∈ Finset.range (j.val.2 + 1),
          (j.val.2.choose i : ℂ) * (y : ℂ) ^ (j.val.2 - i) * ab j.val.1 i x := by
    refine Set.EqOn.closure (f := fun x ↦ a j (T y x)) (g := fun x ↦
        Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) *
          ∑ i ∈ Finset.range (j.val.2 + 1),
            (j.val.2.choose i : ℂ) * (y : ℂ) ^ (j.val.2 - i) * ab j.val.1 i x)
      (fun z hz ↦ ?_) ?_ ?_ (hcl x hx)
    · simp only [hjet j y hy z hz, habd]
    · exact (a j).continuous.comp (T y).continuous
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        continuous_const.mul (ab j.val.1 i).continuous)
  -- `A` keeps the closure.
  have hA𝓗 (x : H) (hx : x ∈ S₀.topologicalClosure) : A x ∈ S₀.topologicalClosure := by
    rw [hA x hx]
    have : CompleteSpace S₀.topologicalClosure := h𝓗cl.completeSpace_coe
    have hmem (y : ℝ) : ψ y • T y x ∈ S₀.topologicalClosure := by
      rcases lt_or_ge y 0 with hy | hy
      · rw [hψneg y hy, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (hT𝓗 y hy x hx)
    have h := (S₀.topologicalClosure).subtypeₗᵢ.integral_comp_comm (μ := volume)
      (fun y ↦ (⟨ψ y • T y x, hmem y⟩ : S₀.topologicalClosure))
    have e : (∫ y, ψ y • T y x) = (S₀.topologicalClosure).subtypeₗᵢ
        (∫ y, (⟨ψ y • T y x, hmem y⟩ : S₀.topologicalClosure)) := h
    rw [e]
    exact Submodule.coe_mem _
  -- The coordinates of `A x` are the triangular combinations `B j x`.
  have hBA (j : {j : ℝ × ℕ // j.2 < m j.1}) (x : H) (hx : x ∈ S₀.topologicalClosure) :
      B j x = a j (A x) := by
    rw [hA x hx]
    have hint : Integrable (fun y ↦ ψ y • T y x) :=
      (hψc.smul (hTc x)).integrable_of_hasCompactSupport hψs.smul_right
    have hintl (l : ℕ) : Integrable (fun y : ℝ ↦
        ψ y * Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) * (y : ℂ) ^ l) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (hψs.mono fun y hy ↦ left_ne_zero_of_mul (left_ne_zero_of_mul hy))
    have hpt (y : ℝ) : a j (ψ y • T y x) = ∑ i ∈ Finset.range (j.val.2 + 1),
        ((j.val.2.choose i : ℂ) * ab j.val.1 i x) *
          (ψ y * Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) *
            (y : ℂ) ^ (j.val.2 - i)) := by
      rw [map_smul, smul_eq_mul]
      rcases lt_or_ge y 0 with hy | hy
      · simp [hψneg y hy]
      · rw [hjetT j y hy x hx, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← (a j).integral_comp_comm hint, integral_congr_ae (ae_of_all _ hpt),
      integral_finsetSum _ fun i _ ↦ (hintl _).const_mul _, hBapply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hmom]
    ring
  -- Rapid decay of the triangular coordinates.
  let Ca : ℝ := max C 0
  have hCa : 0 ≤ Ca := le_max_right _ _
  have habn (t : ℝ) (i : ℕ) : ‖ab t i‖ ≤ Ca := by
    by_cases h : i < m t
    · rw [hab t i h]
      exact (haC _).trans (le_max_left _ _)
    · rw [hab0 t i h, norm_zero]
      exact hCa
  have hBnorm (j : {j : ℝ × ℕ // j.2 < m j.1}) :
      (1 + |j.val.1|) ^ (N + 2) * ‖B j‖ ≤ 2 ^ r * D * Ca := by
    have hpos : 0 ≤ (1 + |j.val.1|) ^ (N + 2) := by positivity
    have h1 : ‖B j‖ ≤ ∑ i ∈ Finset.range (j.val.2 + 1),
        (j.val.2.choose i : ℝ) * ‖M (j.val.2 - i) j.val.1‖ * Ca := by
      rw [hBdef]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (habn _ _) (by positivity)
    have h2 : (1 + |j.val.1|) ^ (N + 2) * ‖B j‖ ≤
        ∑ i ∈ Finset.range (j.val.2 + 1), (j.val.2.choose i : ℝ) * D * Ca := by
      refine (mul_le_mul_of_nonneg_left h1 hpos).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hDi := hD (j.val.2 - i) ((Nat.sub_le _ _).trans_lt (hr j)) j.val.1
      calc (1 + |j.val.1|) ^ (N + 2) *
            ((j.val.2.choose i : ℝ) * ‖M (j.val.2 - i) j.val.1‖ * Ca)
          = (j.val.2.choose i : ℝ) *
            ((1 + |j.val.1|) ^ (N + 2) * ‖M (j.val.2 - i) j.val.1‖) * Ca := by ring
        _ ≤ (j.val.2.choose i : ℝ) * D * Ca := by gcongr
    have h3 : ∑ i ∈ Finset.range (j.val.2 + 1), (j.val.2.choose i : ℝ) * D * Ca =
        2 ^ j.val.2 * D * Ca := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j.val.2
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (hr j).le) hD0) hCa)
  let K : ℝ := Ca * (2 ^ r * D * Ca)
  let w : {j : ℝ × ℕ // j.2 < m j.1} → ℝ := fun j ↦ K * ((1 + |j.val.1|) ^ 2)⁻¹
  have hw : Summable w := hsum.mul_left K
  have hBw (j : {j : ℝ × ℕ // j.2 < m j.1}) : ‖B j‖ * ‖e j‖ ≤ w j := by
    have hpos : 0 < 1 + |j.val.1| := by positivity
    have he' : ‖e j‖ ≤ Ca * (1 + |j.val.1|) ^ N :=
      (heC j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖B j‖ * ‖e j‖ ≤ ‖B j‖ * (Ca * (1 + |j.val.1|) ^ N) :=
          mul_le_mul_of_nonneg_left he' (norm_nonneg _)
      _ = Ca * ((1 + |j.val.1|) ^ (N + 2) * ‖B j‖) * ((1 + |j.val.1|) ^ 2)⁻¹ := by
          rw [pow_add]
          field_simp
      _ ≤ Ca * (2 ^ r * D * Ca) * ((1 + |j.val.1|) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBnorm j) hCa) (by positivity)
  -- The diagonal entries.
  have hlam (j : {j : ℝ × ℕ // j.2 < m j.1}) : B j (e j) = M₀ j.val.1 := by
    rw [hBapply, Finset.sum_eq_single j.val.2]
    · have e1 : a ⟨(j.val.1, j.val.2), j.property⟩ (e j) = 1 := hbi1 j
      rw [hab _ _ j.property, e1, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul, mul_one,
        hM₀]
    · intro i hi hne
      rw [hab _ _ (hlow j hi), hbi0 _ _ fun h ↦ hne (congrArg
        (fun k : {j : ℝ × ℕ // j.2 < m j.1} ↦ k.val.2) h), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  have hB𝓓 (j : {j : ℝ × ℕ // j.2 < m j.1}) (x : H) (hx : x ∈ 𝓓) : B j x = 0 := by
    rw [hBapply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hab _ _ (hlow j hi), ha𝓓 _ x hx, mul_zero]
  obtain ⟨R, hlim, hR𝓗, hR𝓓, hRA, htr⟩ := packetConvolution_of_coordinates
    S₀.topologicalClosure 𝓓 h𝓗cl a B e A (fun j ↦ M₀ j.val.1) w hw hbi1 hbi0
    (fun j ↦ Submodule.le_topologicalClosure _ (he j)) hB𝓓 hBA hA𝓗 htot hBw hlam
  exact ⟨B, R, hBA, hlim, hR𝓗, hR𝓓, hA𝓗, hRA, htr⟩

-- The packet hypotheses that the proof does not use keep the statement parallel to
-- `primaryDivisorialAbsolutePW_packetBasis`.
set_option linter.unusedVariables false in
open Classical in
/-- Paper: (11.2.2.12), p. 491, and (11.3.1.4), p. 494, as used on p. 496. Clause 4 of
`primaryDivisorialAbsolutePW_stageBasis` for one prime packet: for coordinates and
lifts with the conclusions of `primaryDivisorialAbsolutePW_packetBasis`, the finite-rank kernels
`∑ (a j ∘ A(φ)) ⊗ v j` converge in trace norm to an operator that maps into `𝓗`, kills `𝓓`,
induces the convolution on `𝓗 / 𝓓` and has trace `∑_j M_φ(i t_j - 1/2)`.
Reconstruction: by `adelePolar_forwardDilation` the coordinates of a convolution are the
binomial combination of the coordinates with the derivatives of `M_φ` at `i t - 1/2`; these
decay (`nuclearityTestMellin_iteratedDeriv_rapidDecay`), so the triangular kernels converge in
trace norm (`traceNorm_tendsto_of_hasSum_subseries`); the trace is the sum of the diagonal. -/
theorem primaryDivisorialAbsolutePW_packetConvolution (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hpS : ∀ v ∈ S, v.under (𝓞 ℚ) ≠ p)
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    {d : ℝ} (hcard : 2 * ((above(p)).card : ℝ) ≤ d)
    {X α s : ℝ} (hX : 0 < X) (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (v : OrbitalJetIndex χ above(p) d → P₀)
    (hv : ∀ j, v j ∈ primaryDivisorialAbsolutePWTests (F := F) S X)
    (a : OrbitalJetIndex χ above(p) d → StrongDual ℂ Strip(α, s)) (C : ℝ) (N : ℕ)
    (ha𝓓 : ∀ j, ∀ x ∈ ((primaryDivisorialAbsolutePWTests (F := F) S X ⊓ Den(χ, p)).map
      u).topologicalClosure, a j x = 0)
    (hajet : ∀ j (f : P₀), f ∈ primaryDivisorialAbsolutePWTests (F := F) S X →
      a j (u f) = jet(χ, j.val.1, j.val.2, f))
    (hbi : ∀ i j, a i (u (v j)) = if i = j then 1 else 0)
    (haC : ∀ j, ‖a j‖ ≤ C) (hvC : ∀ j, ‖u (v j)‖ ≤ C * (1 + |j.val.1|) ^ N)
    (htot : ∀ x ∈ ((primaryDivisorialAbsolutePWTests (F := F) S X).map u).topologicalClosure,
      (∀ j, a j x = 0) →
        x ∈ ((primaryDivisorialAbsolutePWTests (F := F) S X ⊓ Den(χ, p)).map
          u).topologicalClosure) :
    let 𝓗 : Submodule ℂ Strip(α, s) :=
      ((primaryDivisorialAbsolutePWTests (F := F) S X).map u).topologicalClosure
    let 𝓓 : Submodule ℂ Strip(α, s) :=
      ((primaryDivisorialAbsolutePWTests (F := F) S X ⊓ Den(χ, p)).map u).topologicalClosure
    ∀ φ : 𝒟, tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ ((ideleClassNorm F g).val : ℝ)} →
      ∃ (B : OrbitalJetIndex χ above(p) d → StrongDual ℂ Strip(α, s))
        (R : nuclearEndomorphisms Strip(α, s)),
        (∀ j, ∀ x ∈ 𝓗, B j x = a j (conv(hα, hs, φ) x)) ∧
        Tendsto (fun I : Finset (OrbitalJetIndex χ above(p) d) ↦ traceNorm (R - ∑ j ∈ I,
          (⟨(B j).smulRight (u (v j)), smulRight_mem_nuclearEndomorphisms _ _⟩ :
            nuclearEndomorphisms Strip(α, s)))) atTop (𝓝 0) ∧
        (∀ x, R.val x ∈ 𝓗) ∧ (∀ x ∈ 𝓓, R.val x = 0) ∧
        (∀ x ∈ 𝓗, conv(hα, hs, φ) x ∈ 𝓗) ∧
        (∀ x ∈ 𝓗, R.val x - conv(hα, hs, φ) x ∈ 𝓓) ∧
        HasSum (fun j : OrbitalJetIndex χ above(p) d ↦
          nuclearityTestMellin χ φ ((j.val.1 : ℂ) * Complex.I - 1 / 2)) (hilbertTrace R) := by
  intro 𝓗 𝓓 φ hφ
  -- (`obtain` directly on these applications is slow in `whnf`; going through `have` is not.)
  have hDil := adelePolar_forwardDilation χ
  obtain ⟨Dil, -, hbox, -, -, hjetD, hdil⟩ := hDil
  have hT := hdil hα hs u hu
  obtain ⟨T, -, hTc, hTu, hconvT⟩ := hT
  have hψ := hconvT φ hφ
  obtain ⟨ψ, hψc, hψs, hψpos, hψconv, hmom⟩ := hψ
  have hMb := packetConvolution_mellinBound χ φ (N + 2) ⌈(d - 1) / 2⌉₊
  obtain ⟨D, hD0, hD⟩ := hMb
  have hjet (j : OrbitalJetIndex χ above(p) d) (y : ℝ) (hy : 0 ≤ y)
      (z : Strip(α, s)) (hz : z ∈ (primaryDivisorialAbsolutePWTests (F := F) S X).map u) :
      a j (T y z) = Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) *
        ∑ i ∈ Finset.range (j.val.2 + 1), (j.val.2.choose i : ℂ) * (y : ℂ) ^ (j.val.2 - i) *
          (if h : i < spectralBoundaryMultiplicity d
              (orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I)) then
            a ⟨(j.val.1, i), h⟩ z else 0) := by
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
    rw [← hTu y f, hajet j _ (hbox y hy S X f hf), hjetD y f j.val.1 j.val.2]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < spectralBoundaryMultiplicity d
        (orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I)) :=
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt j.property
    rw [dite_eq_left hi', hajet ⟨(j.val.1, i), hi'⟩ f hf]
  exact packetConvolution_of_dilations
    (fun t ↦ spectralBoundaryMultiplicity d
      (orbitalEulerMultiplicity χ above(p) ((t : ℂ) * Complex.I)))
    ⌈(d - 1) / 2⌉₊ (fun j ↦ Nat.lt_ceil.mpr ((lt_spectralBoundaryMultiplicity _ _ _).mp j.property).2)
    ((primaryDivisorialAbsolutePWTests (F := F) S X).map u) 𝓓 a (fun j ↦ u (v j)) C N haC hvC
    (orbitalJetIndex_summable χ above(p) d) (fun j ↦ by rw [hbi, ite_eq_left rfl])
    (fun i j hij ↦ by rw [hbi, ite_eq_right hij]) (fun j ↦ Submodule.mem_map_of_mem (hv j)) ha𝓓 htot
    T hTc (fun y hy z hz ↦ by
      obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
      rw [← hTu y f]
      exact Submodule.mem_map_of_mem (hbox y hy S X f hf))
    hjet ψ hψc hψs hψpos (fun x ↦ conv(hα, hs, φ) x)
    (fun x hx ↦ hψconv x (Submodule.topologicalClosure_mono LinearMap.map_le_range hx))
    (fun l t ↦ iteratedDeriv l (nuclearityTestMellin χ φ) ((t : ℂ) * Complex.I - 1 / 2)) hmom
    D hD0 hD (fun t ↦ nuclearityTestMellin χ φ ((t : ℂ) * Complex.I - 1 / 2))
    (fun t ↦ by simp only [iteratedDeriv_zero])

end StageBasisConvolution

end RiemannMasullo
