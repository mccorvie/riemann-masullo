module

public import RiemannMasullo.Ch10_TraceSpectral.Sec3
import RiemannMasullo.Ch10_TraceSpectral.Sec3_LineGram
import RiemannMasullo.Ch11_ShellStructure.Sec2a
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Uniformly bounded cluster blocks force separated clusters

Masullo, Remark 10.2.1.5, p. 444, and Proposition 10.2.2.2, pp. 446–447. The paper claims that
the spectral Markushevich bases are normalized, so that their primal vectors are bounded. On one
isotype this fails because zeros come arbitrarily close (ERRATA row F158). The uniform bound of
Proposition 10.2.2.2 on the strip rests on three recorded gaps, #7220, #7453 and #7485
(ERRATA row I277). A natural repair groups close zeros into finite clusters and asks only that
the block projections of the clusters be bounded by one constant.

The finding concerns that repair. If the block projections of a partition of the zeros of
the strip into finite clusters are uniformly bounded, then two zeros of one angular component
with one real offset that lie in different clusters are at least a fixed distance apart. This
holds for every width `α ≥ 0` and every order `s > 1`.

* `norm_jet_le_blockProjection_mul`: for `z` in a finite set `K` and `w` outside it,
  `‖Λ_{z,m}‖ ≤ ‖P_K‖ · ‖Λ_{z,m} - Λ_{w,m'}‖`, where `P_K` is the block projection of `K`.
* `SpectralClusterBlocksUniformlyBounded.jet_separation`: uniformly bounded blocks keep the jets
  on the two sides of every cluster boundary apart.
* `spectralStripJet_sub_norm_sq_le_holder`: two order-zero jets of one component and one real
  offset are at squared distance at most `K |t - u|^{2β}`, for `0 ≤ β ≤ 1` and `2β < s - 1`.
* `spectralStripClusterBlocks_uniform_separation`: the fixed distance between clusters, for
  every width and every order `s > 1`.
* `spectralStripClusterBlocks_uniform_separation_line_two`: at width zero and order two the
  distance is at least `-log (1 - 1 / (2 C²))`.

Known results, not formalised here. With finite clusters, a component with infinitely many zeros
on one vertical line has infinitely many cluster boundaries there. So it has infinitely many gaps
of at least the fixed distance between consecutive ordinates. For `F = ℚ`, `a = 1/2` and the
trivial character, the Riemann hypothesis puts every nontrivial zero of ζ on that line.
Littlewood's theorem says that the gaps between consecutive ordinates of the zeros of ζ tend to
zero (Titchmarsh, *The Theory of the Riemann Zeta-Function*, Theorem 9.12). Together they rule
out uniformly bounded blocks of finite clusters for that component. Nothing imports this file.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped BigOperators NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

section Abstract

variable {H J Z : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The block projection of a finite set of zeros reproduces the coordinates of that set and
annihilates the others. -/
theorem blockProjection_coordinate [DecidableEq Z] (x : J → H) (Λ : J → StrongDual ℂ H)
    (hb : IsSpectralMarkushevichBasis x Λ) (N : Z → ℕ) (jet : (z : Z) → Fin (N z) → J)
    (hjet : Injective (fun j : (z : Z) × Fin (N z) ↦ jet j.1 j.2)) (K : Finset Z)
    (z : Z) (m : Fin (N z)) (v : H) :
    Λ (jet z m) (spectralConvolutionFiniteSum (ContinuousLinearMap.id ℂ H) x Λ K N jet v) =
      if z ∈ K then Λ (jet z m) v else 0 := by
  simp only [spectralConvolutionFiniteSum, sum_apply, map_sum,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  split_ifs with hz
  · rw [Finset.sum_eq_single_of_mem z hz]
    · rw [Finset.sum_eq_single m]
      · rw [hb.1, mul_one]
      · intro k _ hk
        have hne : jet z k ≠ jet z m :=
          fun h ↦ hk (eq_of_heq (Sigma.mk.inj_iff.mp (hjet (a₁ := ⟨z, k⟩) (a₂ := ⟨z, m⟩) h)).2)
        rw [hb.2.1 _ _ hne, mul_zero]
      · simp
    · intro w _ hw
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : jet w k ≠ jet z m :=
        fun h ↦ hw (congrArg Sigma.fst (hjet (a₁ := ⟨w, k⟩) (a₂ := ⟨z, m⟩) h))
      rw [hb.2.1 _ _ hne, mul_zero]
  · refine Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : jet w k ≠ jet z m := fun h ↦ by
      have hwz : w = z := congrArg Sigma.fst (hjet (a₁ := ⟨w, k⟩) (a₂ := ⟨z, m⟩) h)
      exact hz (hwz ▸ hw)
    rw [hb.2.1 _ _ hne, mul_zero]

/-- Paper: Remark 10.2.1.5, p. 444, at cluster level. Across a cluster boundary the block
projection is at least the norm of a jet of the cluster over its distance to a jet outside.
The reason is `(Λ_{z,m} - Λ_{w,m'}) ∘ P_K = Λ_{z,m}`. For `K = {z}` this is the argument of
F158.
Reconstruction: The paper states no cluster form. This is the step that tests the cluster form
`SpectralClusterBlocksUniformlyBounded`. -/
theorem norm_jet_le_blockProjection_mul (x : J → H) (Λ : J → StrongDual ℂ H)
    (hb : IsSpectralMarkushevichBasis x Λ) (N : Z → ℕ) (jet : (z : Z) → Fin (N z) → J)
    (hjet : Injective (fun j : (z : Z) × Fin (N z) ↦ jet j.1 j.2)) (K : Finset Z)
    {z w : Z} (hz : z ∈ K) (hw : w ∉ K) (m : Fin (N z)) (m' : Fin (N w)) :
    ‖Λ (jet z m)‖ ≤
      ‖spectralConvolutionFiniteSum (ContinuousLinearMap.id ℂ H) x Λ K N jet‖ *
        ‖Λ (jet z m) - Λ (jet w m')‖ := by
  classical
  set P := spectralConvolutionFiniteSum (ContinuousLinearMap.id ℂ H) x Λ K N jet with hP
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 := blockProjection_coordinate x Λ hb N jet hjet K z m v
  have h2 := blockProjection_coordinate x Λ hb N jet hjet K w m' v
  simp only [hz, hw, ↓reduceIte] at h1 h2
  have hv : Λ (jet z m) v = (Λ (jet z m) - Λ (jet w m')) (P v) := by
    rw [sub_apply, h1, h2, sub_zero]
  rw [hv]
  calc ‖(Λ (jet z m) - Λ (jet w m')) (P v)‖
      ≤ ‖Λ (jet z m) - Λ (jet w m')‖ * ‖P v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖Λ (jet z m) - Λ (jet w m')‖ * (‖P‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (P.le_opNorm v) (norm_nonneg _)
    _ = ‖P‖ * ‖Λ (jet z m) - Λ (jet w m')‖ * ‖v‖ := by ring

/-- Paper: Remark 10.2.1.5, p. 444, and Proposition 10.2.2.2, pp. 446–447, at cluster level,
in the uniform form. The zeros are partitioned into finite clusters whose block projections are
bounded in operator norm by one constant. This is a proposition and asserts nothing.
Reconstruction: The paper states boundedness of single vectors, which fails (F158). This
replaces single zeros by finite clusters. It is the candidate repair that this file tests, and
`jet_separation` shows that it still fails when clusters come close. -/
def SpectralClusterBlocksUniformlyBounded (x : J → H) (Λ : J → StrongDual ℂ H) (N : Z → ℕ)
    (jet : (z : Z) → Fin (N z) → J) : Prop :=
  ∃ (P : Set (Finset Z)) (C : ℝ), P.PairwiseDisjoint id ∧ (∀ z : Z, ∃ K ∈ P, z ∈ K) ∧
    ∀ K ∈ P, ‖spectralConvolutionFiniteSum (ContinuousLinearMap.id ℂ H) x Λ K N jet‖ ≤ C

/-- Paper: Remark 10.2.1.5, p. 444, and Proposition 10.2.2.2, pp. 446–447, at cluster level.
Uniformly bounded cluster blocks force the jets on the two sides of every cluster boundary
apart: `‖Λ_{z,m}‖ ≤ C ‖Λ_{z,m} - Λ_{w,m'}‖` for `z` in a cluster and `w` outside it.
Reconstruction: A consequence of the cluster form `SpectralClusterBlocksUniformlyBounded`,
which the paper does not state. -/
theorem SpectralClusterBlocksUniformlyBounded.jet_separation {x : J → H}
    {Λ : J → StrongDual ℂ H} {N : Z → ℕ} {jet : (z : Z) → Fin (N z) → J}
    (h : SpectralClusterBlocksUniformlyBounded x Λ N jet) (hb : IsSpectralMarkushevichBasis x Λ)
    (hjet : Injective (fun j : (z : Z) × Fin (N z) ↦ jet j.1 j.2)) :
    ∃ (P : Set (Finset Z)) (C : ℝ), P.PairwiseDisjoint id ∧ (∀ z : Z, ∃ K ∈ P, z ∈ K) ∧
      ∀ K ∈ P, ∀ z ∈ K, ∀ w ∉ K, ∀ (m : Fin (N z)) (m' : Fin (N w)),
        ‖Λ (jet z m)‖ ≤ C * ‖Λ (jet z m) - Λ (jet w m')‖ := by
  obtain ⟨P, C, hd, hc, hC⟩ := h
  refine ⟨P, C, hd, hc, fun K hK z hz w hw m m' ↦ ?_⟩
  exact (norm_jet_le_blockProjection_mul x Λ hb N jet hjet K hz hw m m').trans
    (mul_le_mul_of_nonneg_right (hC K hK) (norm_nonneg _))

end Abstract

section Holder

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "hm𝔽" =>
  (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ : IsModulation m𝔽)
local notation "ν𝔽" => canonicalModulatedHaar m𝔽 hm𝔽
local notation "logNorm" => (logIdeleClassNorm F)
local notation "μ'(" α ", " s ")" => (μ𝔽 |>.withDensity fun g ↦
  ENNReal.ofReal (intervalSobolevDensity (-α) α s (logNorm g))⁻¹)
local notation "uJet(" χ ", " hα ", " hs ", " j ")" =>
  (spectralStripJet_memLp χ hα hs j).toLp
    (spectralZeroJet (F := F) (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2)

local instance clusterBlocksCanonicalHaar : (ν𝔽).IsHaarMeasure :=
  (existsUnique_canonicalModulatedHaar m𝔽 hm𝔽).exists.choose_spec.1

private theorem clusterBlocks_log_preserving : MeasurePreserving (logIdeleClassNorm F) μ𝔽
    (Measure.haarScalarFactor μ𝔽 ν𝔽 • volume) := by
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ𝔽 ν𝔽]
  exact (orbitalJet_logNorm_measurePreserving (F := F)).smul_measure _

private theorem clusterBlocks_lp_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ g, ‖u g‖ ^ 2 ∂μ := by
  have hre : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [← hre, L2.inner_def]
  have hre_int : (∫ g, inner ℂ (u g) (u g) ∂μ).re = ∫ g, (inner ℂ (u g) (u g)).re ∂μ :=
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)).symm
  rw [hre_int]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (u g)

private theorem clusterBlocks_density_pos (α s x : ℝ) :
    0 < intervalSobolevDensity (-α) α s x :=
  mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)

private theorem clusterBlocks_density_measurable (α s : ℝ) :
    Measurable fun g : C𝔽 ↦ ENNReal.ofReal (intervalSobolevDensity (-α) α s (logNorm g))⁻¹ := by
  have hD : Continuous (intervalSobolevDensity (-α) α s) := by
    unfold intervalSobolevDensity
    exact (by fun_prop : Continuous fun x : ℝ ↦
        max (Real.exp (2 * -α * x)) (Real.exp (2 * α * x))).mul
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).rpow_const
        fun x ↦ Or.inl (by positivity))
  exact (hD.comp (orbitalJet_logNorm_continuous (F := F))).measurable.inv.ennreal_ofReal

/-- The chord from `1` to `e^{iθ}` is at most `2` and at most `|θ|`, so its square is at most
`4^{1-β} |θ|^{2β}` for `0 ≤ β ≤ 1`. -/
private theorem clusterBlocks_chord_sq_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ (4 : ℝ) ^ (1 - β) * |θ| ^ (2 * β) := by
  set c := ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have hc2 : c ≤ 2 := by
    calc c ≤ ‖Complex.exp (Complex.I * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [Complex.norm_exp_I_mul_ofReal, norm_one]
        norm_num
  have hcθ : c ≤ |θ| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    rwa [Real.norm_eq_abs] at h
  have hsum : 2 * (1 - β) + 2 * β = (2 : ℝ) := by ring
  have hsplit : c ^ 2 = c ^ (2 * (1 - β)) * c ^ (2 * β) := by
    rw [← Real.rpow_add' hc0 (by rw [hsum]; norm_num), hsum, Real.rpow_two]
  have h4 : (4 : ℝ) ^ (1 - β) = (2 : ℝ) ^ (2 * (1 - β)) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    norm_num
  rw [hsplit, h4]
  exact mul_le_mul (Real.rpow_le_rpow hc0 hc2 (by linarith))
    (Real.rpow_le_rpow hc0 hcθ (by linarith)) (Real.rpow_nonneg hc0 _)
    (Real.rpow_nonneg (by norm_num) _)

/-- Two order-zero jets of one character and one real offset differ by the real exponential
weight times the chord of their phase difference. -/
private theorem clusterBlocks_jet_sub_norm (η : PontryaginDual C𝔽) (b t u : ℝ) (g : C𝔽) :
    ‖spectralZeroJet η b t 0 g - spectralZeroJet η b u 0 g‖ =
      Real.exp (b * logNorm g) *
        ‖Complex.exp (Complex.I * (((t - u) * logNorm g : ℝ) : ℂ)) - 1‖ := by
  have hp : (0 : ℝ) < ((ideleClassNorm F g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hform (v : ℝ) : spectralZeroJet η b v 0 g =
      (η g : ℂ) * Complex.exp ((logNorm g : ℂ) * ((b : ℂ) + (v : ℂ) * Complex.I)) := by
    change ((η g : ℂ) * (((ideleClassNorm F g).val : ℝ) : ℂ) ^
      (((b : ℝ) : ℂ) + (v : ℂ) * Complex.I)) * _ ^ 0 = _
    rw [pow_zero, mul_one, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_log hp.le]
  have hsplit : Complex.exp ((logNorm g : ℂ) * ((b : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.exp ((logNorm g : ℂ) * ((b : ℂ) + (u : ℂ) * Complex.I)) =
      Complex.exp ((logNorm g : ℂ) * ((b : ℂ) + (u : ℂ) * Complex.I)) *
        (Complex.exp (Complex.I * (((t - u) * logNorm g : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hform, hform, ← mul_sub, norm_mul, Circle.norm_coe, one_mul, hsplit, norm_mul,
    Complex.norm_exp]
  congr 2
  simp [mul_comm]

/-- The pointwise bound behind the Hölder estimate: for a real offset `b` in `[-α, α]`, the
reciprocal strip weight absorbs `e^{2bx}`, and the chord bound leaves an integrable profile. -/
private theorem clusterBlocks_integrand_le {α s β b : ℝ} (hb : b ∈ Icc (-α) α) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (d x : ℝ) :
    (intervalSobolevDensity (-α) α s x)⁻¹ *
        (Real.exp (b * x) * ‖Complex.exp (Complex.I * ((d * x : ℝ) : ℂ)) - 1‖) ^ 2 ≤
      (4 : ℝ) ^ (1 - β) * |d| ^ (2 * β) * (1 + ‖x‖ ^ 2) ^ (-(s - 2 * β) / 2) := by
  set R := (1 + x ^ 2) ^ (s / 2) with hR_def
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  set M := max (Real.exp (2 * -α * x)) (Real.exp (2 * α * x)) with hM_def
  have hM0 : 0 < M := lt_max_of_lt_left (Real.exp_pos _)
  have hM : Real.exp (2 * b * x) ≤ M := by
    rcases le_total 0 x with hx | hx
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (by nlinarith [hb.2]))
    · exact le_max_of_le_left (Real.exp_le_exp.mpr (by nlinarith [hb.1]))
  have hdens : intervalSobolevDensity (-α) α s x = M * R := rfl
  have h1 : (intervalSobolevDensity (-α) α s x)⁻¹ * Real.exp (2 * b * x) ≤ R⁻¹ := by
    rw [hdens, mul_inv, mul_comm M⁻¹, mul_assoc]
    calc R⁻¹ * (M⁻¹ * Real.exp (2 * b * x)) ≤ R⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (inv_mul_le_one_of_le₀ hM hM0.le) (inv_nonneg.mpr hR.le)
      _ = R⁻¹ := mul_one _
  have h2 := clusterBlocks_chord_sq_le hβ0 hβ1 (d * x)
  have h3 : |d * x| ^ (2 * β) ≤ |d| ^ (2 * β) * (1 + x ^ 2) ^ β := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.rpow_mul (abs_nonneg x), Real.rpow_two, sq_abs]
    exact Real.rpow_le_rpow (sq_nonneg x) (by linarith) hβ0
  have h4 : (1 + x ^ 2) ^ β * R⁻¹ = (1 + ‖x‖ ^ 2) ^ (-(s - 2 * β) / 2) := by
    rw [Real.norm_eq_abs, sq_abs, ← div_eq_mul_inv, hR_def, ← Real.rpow_sub (by positivity)]
    congr 1
    ring
  have hexp : Real.exp (b * x) ^ 2 = Real.exp (2 * b * x) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc (intervalSobolevDensity (-α) α s x)⁻¹ *
        (Real.exp (b * x) * ‖Complex.exp (Complex.I * ((d * x : ℝ) : ℂ)) - 1‖) ^ 2
      = ((intervalSobolevDensity (-α) α s x)⁻¹ * Real.exp (2 * b * x)) *
          ‖Complex.exp (Complex.I * ((d * x : ℝ) : ℂ)) - 1‖ ^ 2 := by
        rw [mul_pow, hexp]
        ring
    _ ≤ R⁻¹ * ((4 : ℝ) ^ (1 - β) * |d * x| ^ (2 * β)) :=
        mul_le_mul h1 h2 (sq_nonneg _) (inv_nonneg.mpr hR.le)
    _ ≤ R⁻¹ * ((4 : ℝ) ^ (1 - β) * (|d| ^ (2 * β) * (1 + x ^ 2) ^ β)) := by
        gcongr
    _ = (4 : ℝ) ^ (1 - β) * |d| ^ (2 * β) * ((1 + x ^ 2) ^ β * R⁻¹) := by ring
    _ = _ := by rw [h4]

/-- Paper: Proposition 10.2.2.2, p. 447, the norm integral of its proof, applied to the
difference of two jets. Two order-zero strip jets of one angular component and one real offset
are Hölder close in their ordinates: for `0 ≤ β ≤ 1` with `2β < s - 1` there is one constant
`K` with `‖η_{b,t} - η_{b,u}‖² ≤ K |t - u|^{2β}`, for every component and every offset in the
strip.
Deviation: The paper computes the norms of single jets only. The proof uses
`e^{2bL - 2α|L|} ≤ 1`, the chord bound `|e^{iθ} - 1|² ≤ 4^{1-β} |θ|^{2β}` and the integrability
of `(1 + L²)^{-(s - 2β)/2}`. -/
theorem spectralStripJet_sub_norm_sq_le_holder (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    {a α s β : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hβs : 2 * β < s - 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j k : SpectralStripJetIndex χ a α s, j.val.1 = k.val.1 →
      j.val.2.1 = k.val.2.1 → j.val.2.2.2 = 0 → k.val.2.2.2 = 0 →
      ‖uJet(χ, hα, hs, j) - uJet(χ, hα, hs, k)‖ ^ 2 ≤
        K * |j.val.2.2.1 - k.val.2.2.1| ^ (2 * β) := by
  let ψ : ℝ → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(s - 2 * β) / 2)
  have hψi : Integrable ψ volume :=
    integrable_rpow_neg_one_add_norm_sq (by simp only [Module.finrank_self]; push_cast; linarith)
  have hψL : Integrable (fun g : C𝔽 ↦ ψ (logNorm g)) μ𝔽 :=
    (clusterBlocks_log_preserving (F := F)).integrable_comp_of_integrable
      hψi.smul_measure_nnreal
  refine ⟨(4 : ℝ) ^ (1 - β) * ∫ g, ψ (logNorm g) ∂μ𝔽,
    mul_nonneg (by positivity) (integral_nonneg fun g ↦ by positivity), ?_⟩
  intro j k hω hb hj0 hk0
  have hbj : j.val.2.1 ∈ Icc (-α) α := (SpectralStripJetIndex.mem_strip_order_pos hα j).1
  have hpt (g : C𝔽) :
      ‖spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2 g -
        spectralZeroJet (χ k.val.1) k.val.2.1 k.val.2.2.1 k.val.2.2.2 g‖ =
      Real.exp (j.val.2.1 * logNorm g) *
        ‖Complex.exp (Complex.I * (((j.val.2.2.1 - k.val.2.2.1) * logNorm g : ℝ) : ℂ)) - 1‖ := by
    rw [← hω, ← hb, hj0, hk0]
    exact clusterBlocks_jet_sub_norm _ _ _ _ g
  calc ‖uJet(χ, hα, hs, j) - uJet(χ, hα, hs, k)‖ ^ 2
      = ∫ g, ‖(uJet(χ, hα, hs, j) - uJet(χ, hα, hs, k)) g‖ ^ 2 ∂(μ'(α, s)) :=
        clusterBlocks_lp_norm_sq _
    _ = ∫ g, ‖spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2 g -
          spectralZeroJet (χ k.val.1) k.val.2.1 k.val.2.2.1 k.val.2.2.2 g‖ ^ 2 ∂(μ'(α, s)) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub uJet(χ, hα, hs, j) uJet(χ, hα, hs, k),
          (spectralStripJet_memLp χ hα hs j).coeFn_toLp,
          (spectralStripJet_memLp χ hα hs k).coeFn_toLp] with g h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
    _ = ∫ g, (intervalSobolevDensity (-α) α s (logNorm g))⁻¹ *
          ‖spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2 g -
            spectralZeroJet (χ k.val.1) k.val.2.1 k.val.2.2.1 k.val.2.2.2 g‖ ^ 2 ∂μ𝔽 := by
        rw [integral_withDensity_eq_integral_toReal_smul (clusterBlocks_density_measurable α s)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (clusterBlocks_density_pos α s _).le),
          smul_eq_mul]
    _ ≤ ∫ g, (4 : ℝ) ^ (1 - β) * |j.val.2.2.1 - k.val.2.2.1| ^ (2 * β) * ψ (logNorm g) ∂μ𝔽 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun g ↦ ?_) (hψL.const_mul _)
          (ae_of_all _ fun g ↦ ?_)
        · exact mul_nonneg (inv_nonneg.mpr (clusterBlocks_density_pos α s _).le) (sq_nonneg _)
        · dsimp only
          rw [hpt]
          exact clusterBlocks_integrand_le hbj hβ0 hβ1 _ _
    _ = (4 : ℝ) ^ (1 - β) * (∫ g, ψ (logNorm g) ∂μ𝔽) *
          |j.val.2.2.1 - k.val.2.2.1| ^ (2 * β) := by
        rw [integral_const_mul]
        ring

end Holder

section Strip

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "Q(" a ", " hI ", " hs ")" => spectralSobolevQuotient F a hI hs
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "shift(" b ", " t ")" => ((b : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I
local notation "order(" χ ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) z
local notation "mult(" χ ", " z ")" => (order(χ, z)).untop₀.toNat

variable (a : ℝ)

local notation "Z(" χ ", " α ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ z.1, shift(a + z.2.1, z.2.2))}
local notation "N(" χ ", " α ", " s ", " z ")" => spectralStripMultiplicity α s (z).val.2.1
  (mult(χ (z).val.1, shift(a + (z).val.2.1, (z).val.2.2)))
local notation "jetOf(" χ ", " α ", " s ")" => (fun (z : Z(χ, α)) (m : Fin (N(χ, α, s, z))) ↦
  (⟨(z.val.1, z.val.2.1, z.val.2.2, m.val), m.isLt⟩ :
    SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s))

/-- The jet indices of the strip zeros are injective in the zero and the order. -/
theorem stripJetOf_injective (χ : PontryaginDual C₁ → PontryaginDual C𝔽) {α s : ℝ} :
    Injective (fun j : (z : Z(χ, α)) × Fin (N(χ, α, s, z)) ↦ jetOf(χ, α, s) j.1 j.2) := by
  rintro ⟨⟨⟨ω, b, t⟩, hz⟩, m⟩ ⟨⟨⟨ω', b', t'⟩, hz'⟩, m'⟩ h
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, h4⟩ := h
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h4))

-- The final definitional check of the jet indices after `subst` needs more than the default.
set_option maxHeartbeats 1000000 in
/-- Paper: Remark 10.2.1.5, p. 444, and Proposition 10.2.2.2, pp. 446–447, at cluster level,
on the line at order two. If the block projections of a partition of the zeros into finite
clusters are uniformly bounded, two zeros of one angular component in different clusters are
at least a fixed distance apart, with an explicit distance.
Reconstruction: A consequence of the cluster form `SpectralClusterBlocksUniformlyBounded`, which
the paper does not state. `jet_separation`, the isometry
`spectralSobolevDualEmbedding_isometry_range` and `spectralStripJet_inner_line_two` of
`Sec3_LineGram` give `‖Λ_z‖² = cπ` and `‖Λ_z - Λ_w‖² = 2cπ(1 - e^{-|t_z - t_w|})`, so the
distance is at least `-log (1 - 1 / (2 C²))`. -/
theorem spectralStripClusterBlocks_uniform_separation_line_two
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (_hχ : IsSpectralBasepointChoice (F := F) (fun ω ↦ χ ω))
    {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (hline : α = 0) (htwo : s = 2)
    (x : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s → Q(a, hStrip(hα), hs))
    (Λ : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s → StrongDual ℂ Q(a, hStrip(hα), hs))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, spectralSobolevDualEmbedding F a hStrip(hα) hs (Λ j) =
      (spectralStripJet_memLp (F := F) (fun ω ↦ χ ω) hα hs j).toLp
        (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (h : SpectralClusterBlocksUniformlyBounded x Λ (fun z : Z(χ, α) ↦ N(χ, α, s, z))
      jetOf(χ, α, s)) :
    ∃ (P : Set (Finset Z(χ, α))) (δ : ℝ), 0 < δ ∧ P.PairwiseDisjoint id ∧
      (∀ z : Z(χ, α), ∃ K ∈ P, z ∈ K) ∧
      ∀ K ∈ P, ∀ z ∈ K, ∀ w : Z(χ, α), w ∉ K → w.val.1 = z.val.1 →
        0 < N(χ, α, s, z) → 0 < N(χ, α, s, w) → δ ≤ |w.val.2.2 - z.val.2.2| := by
  classical
  subst hline htwo
  obtain ⟨P, C, hd, hc, hsep⟩ := h.jet_separation hb (stripJetOf_injective a χ)
  have hiso := (spectralSobolevDualEmbedding_isometry_range (F := F) a hStrip(hα) hs).1
  have hn (f : StrongDual ℂ Q(a, hStrip(hα), hs)) :
      ‖spectralSobolevDualEmbedding F a hStrip(hα) hs f‖ = ‖f‖ :=
    hiso.norm_map_of_map_zero (map_zero _) f
  let δ : ℝ := if 1 < 2 * C ^ 2 then -Real.log (1 - 1 / (2 * C ^ 2)) else 1
  have hδ : 0 < δ := by
    by_cases hC : 1 < 2 * C ^ 2
    · have h0 : 0 < 1 - 1 / (2 * C ^ 2) := by
        rw [sub_pos, div_lt_one (by linarith)]
        exact hC
      have h1 : 1 - 1 / (2 * C ^ 2) < 1 := by
        have : 0 < 1 / (2 * C ^ 2) := by positivity
        linarith
      simp only [δ, hC, ↓reduceIte]
      exact neg_pos.mpr (Real.log_neg h0 h1)
    · simp only [δ, hC, ↓reduceIte]
      exact one_pos
  refine ⟨P, δ, hδ, hd, hc, fun K hK z hz w hw hω hNz hNw ↦ ?_⟩
  let j := jetOf(χ, (0 : ℝ), (2 : ℝ)) z ⟨0, hNz⟩
  let k := jetOf(χ, (0 : ℝ), (2 : ℝ)) w ⟨0, hNw⟩
  have h1 := hsep K hK z hz w hw ⟨0, hNz⟩ ⟨0, hNw⟩
  have e1 : ‖Λ j‖ = ‖(spectralStripJet_memLp (F := F) (fun ω ↦ χ ω) hα hs j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)‖ := by
    rw [← hn, hj]
  have e2 : ‖Λ j - Λ k‖ = ‖(spectralStripJet_memLp (F := F) (fun ω ↦ χ ω) hα hs j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2) -
      (spectralStripJet_memLp (F := F) (fun ω ↦ χ ω) hα hs k).toLp
      (spectralZeroJet (F := F) (χ k.val.1) k.val.2.1 k.val.2.2.1 k.val.2.2.2)‖ := by
    rw [← hn, map_sub, hj, hj]
  have hjj := Isolated.spectralStripJet_inner_line_two χ j j rfl
  have hjk := Isolated.spectralStripJet_inner_line_two χ j k hω.symm
  have hkk := Isolated.spectralStripJet_inner_line_two χ k k rfl
  set uj := (spectralStripJet_memLp (F := F) (fun ω ↦ χ ω) hα hs j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2) with huj
  set uk := (spectralStripJet_memLp (F := F) (fun ω ↦ χ ω) hα hs k).toLp
      (spectralZeroJet (F := F) (χ k.val.1) k.val.2.1 k.val.2.2.1 k.val.2.2.2) with huk
  obtain ⟨Kc, hK1, hK2, hK3⟩ : ∃ Kc : ℝ,
      inner ℂ uj uj = ((Kc * Real.exp (-|j.val.2.2.1 - j.val.2.2.1|) : ℝ) : ℂ) ∧
      inner ℂ uj uk = ((Kc * Real.exp (-|j.val.2.2.1 - k.val.2.2.1|) : ℝ) : ℂ) ∧
      inner ℂ uk uk = ((Kc * Real.exp (-|k.val.2.2.1 - k.val.2.2.1|) : ℝ) : ℂ) :=
    ⟨_, hjj, hjk, hkk⟩
  simp only [sub_self, abs_zero, neg_zero, Real.exp_zero, mul_one] at hK1 hK3
  have hn1 : ‖uj‖ ^ 2 = Kc := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hK1, RCLike.re_to_complex, Complex.ofReal_re]
  have hn3 : ‖uk‖ ^ 2 = Kc := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hK3, RCLike.re_to_complex, Complex.ofReal_re]
  set d := |j.val.2.2.1 - k.val.2.2.1| with hd'
  have hn2 : ‖uj - uk‖ ^ 2 = 2 * Kc - 2 * Kc * Real.exp (-d) := by
    rw [norm_sub_sq (𝕜 := ℂ), hn1, hn3, hK2, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hpos : 0 < ‖Λ j‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h1' := hb.1 j
    rw [h0, zero_apply] at h1'
    exact zero_ne_one h1'
  rw [e1] at h1 hpos
  rw [e2] at h1
  have hsq : ‖uj‖ ^ 2 ≤ C ^ 2 * ‖uj - uk‖ ^ 2 := by
    have h0 : 0 ≤ ‖uj‖ := norm_nonneg _
    calc ‖uj‖ ^ 2 ≤ (C * ‖uj - uk‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = C ^ 2 * ‖uj - uk‖ ^ 2 := by ring
  rw [hn1, hn2] at hsq
  have hKpos : 0 < Kc := hn1 ▸ pow_pos hpos 2
  have hE : 0 < Real.exp (-d) := Real.exp_pos _
  have hmain : 1 ≤ 2 * C ^ 2 * (1 - Real.exp (-d)) := by
    have : Kc * 1 ≤ Kc * (2 * C ^ 2 * (1 - Real.exp (-d))) := by nlinarith
    exact le_of_mul_le_mul_left this hKpos
  have hdz : d = |w.val.2.2 - z.val.2.2| := by
    rw [hd', abs_sub_comm]
  rw [← hdz]
  by_cases hC : 1 < 2 * C ^ 2
  · have hq0 : 0 < 1 - 1 / (2 * C ^ 2) := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hC
    have hle : Real.exp (-d) ≤ 1 - 1 / (2 * C ^ 2) := by
      have h2 : 0 < 2 * C ^ 2 := by linarith
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h2]
      linarith
    have hlog : -d ≤ Real.log (1 - 1 / (2 * C ^ 2)) := by
      rw [← Real.log_exp (-d)]
      exact Real.log_le_log hE hle
    simp only [δ, hC, ↓reduceIte]
    linarith
  · exfalso
    have hC' : 2 * C ^ 2 ≤ 1 := not_lt.mp hC
    nlinarith [mul_pos hE hKpos, sq_nonneg C, mul_nonneg (sq_nonneg C) hE.le]

-- The definitional checks of the jet indices of `z` and `w` need more than the default.
set_option maxHeartbeats 1000000 in
/-- Paper: Remark 10.2.1.5, p. 444, and Proposition 10.2.2.2, pp. 446–447, at cluster level,
for every width and every order `s > 1`. If the block projections of a partition of the zeros
into finite clusters are uniformly bounded, two zeros of one angular component with the same
real offset, in different clusters, are at least a fixed distance apart.
Reconstruction: A consequence of the cluster form `SpectralClusterBlocksUniformlyBounded`, which
the paper does not state. The proof combines `jet_separation`, the lower bound
`spectralStripJet_lowerBound` of Proposition 10.2.2.2 for `‖Λ_z‖`, the isometry
`spectralSobolevDualEmbedding_isometry_range` and the Hölder bound
`spectralStripJet_sub_norm_sq_le_holder` with `β = min 1 ((s - 1) / 4)`. -/
theorem spectralStripClusterBlocks_uniform_separation
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice (F := F) (fun ω ↦ χ ω))
    {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (hs1 : 1 < s)
    (x : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s → Q(a, hStrip(hα), hs))
    (Λ : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s → StrongDual ℂ Q(a, hStrip(hα), hs))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, spectralSobolevDualEmbedding F a hStrip(hα) hs (Λ j) =
      (spectralStripJet_memLp (F := F) (fun ω ↦ χ ω) hα hs j).toLp
        (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (h : SpectralClusterBlocksUniformlyBounded x Λ (fun z : Z(χ, α) ↦ N(χ, α, s, z))
      jetOf(χ, α, s)) :
    ∃ (P : Set (Finset Z(χ, α))) (δ : ℝ), 0 < δ ∧ P.PairwiseDisjoint id ∧
      (∀ z : Z(χ, α), ∃ K ∈ P, z ∈ K) ∧
      ∀ K ∈ P, ∀ z ∈ K, ∀ w : Z(χ, α), w ∉ K → w.val.1 = z.val.1 →
        w.val.2.1 = z.val.2.1 → 0 < N(χ, α, s, z) → 0 < N(χ, α, s, w) →
        δ ≤ |w.val.2.2 - z.val.2.2| := by
  classical
  obtain ⟨P, C, hd, hc, hsep⟩ := h.jet_separation hb (stripJetOf_injective a χ)
  obtain ⟨c₀, hc₀, hlower⟩ := spectralStripJet_lowerBound (a := a) (fun ω ↦ χ ω) hχ hα hs1
  set β : ℝ := min 1 ((s - 1) / 4) with hβ
  have hβ0 : 0 < β := lt_min one_pos (by linarith)
  have hβ1 : β ≤ 1 := min_le_left _ _
  have hβs : 2 * β < s - 1 := by
    have := min_le_right (1 : ℝ) ((s - 1) / 4)
    linarith
  obtain ⟨Kh, hKh0, hKh⟩ :=
    spectralStripJet_sub_norm_sq_le_holder (a := a) (fun ω ↦ χ ω) hα hs hβ0.le hβ1 hβs
  have hiso := (spectralSobolevDualEmbedding_isometry_range (F := F) a hStrip(hα) hs).1
  have hn (f : StrongDual ℂ Q(a, hStrip(hα), hs)) :
      ‖spectralSobolevDualEmbedding F a hStrip(hα) hs f‖ = ‖f‖ :=
    hiso.norm_map_of_map_zero (map_zero _) f
  have hden : 0 < C ^ 2 * Kh + 1 := by positivity
  set q : ℝ := c₀ ^ 2 / (C ^ 2 * Kh + 1) with hq
  have hq0 : 0 < q := div_pos (pow_pos hc₀ 2) hden
  have h2β : 0 < 2 * β := by linarith
  refine ⟨P, q ^ (2 * β)⁻¹, Real.rpow_pos_of_pos hq0 _, hd, hc,
    fun K hK z hz w hw hω hoff hNz hNw ↦ ?_⟩
  let j := jetOf(χ, α, s) z ⟨0, hNz⟩
  let k := jetOf(χ, α, s) w ⟨0, hNw⟩
  set uj := (spectralStripJet_memLp (F := F) (fun ω ↦ χ ω) hα hs j).toLp
      (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2) with huj
  set uk := (spectralStripJet_memLp (F := F) (fun ω ↦ χ ω) hα hs k).toLp
      (spectralZeroJet (F := F) (χ k.val.1) k.val.2.1 k.val.2.2.1 k.val.2.2.2) with huk
  have h1 : ‖uj‖ ≤ C * ‖uj - uk‖ := by
    have h := hsep K hK z hz w hw ⟨0, hNz⟩ ⟨0, hNw⟩
    rwa [← hn, ← hn, map_sub, hj, hj] at h
  have hl : c₀ ≤ ‖uj‖ := hlower j
  have hH : ‖uj - uk‖ ^ 2 ≤ Kh * |z.val.2.2 - w.val.2.2| ^ (2 * β) :=
    hKh j k hω.symm hoff.symm rfl rfl
  by_contra hlt
  have hdist : |z.val.2.2 - w.val.2.2| < q ^ (2 * β)⁻¹ := by
    rw [abs_sub_comm]
    exact not_le.mp hlt
  have hpow : |z.val.2.2 - w.val.2.2| ^ (2 * β) < q := by
    have h := Real.rpow_lt_rpow (abs_nonneg _) hdist h2β
    rwa [Real.rpow_inv_rpow hq0.le h2β.ne'] at h
  have hsq : ‖uj‖ ^ 2 ≤ C ^ 2 * ‖uj - uk‖ ^ 2 := by
    calc ‖uj‖ ^ 2 ≤ (C * ‖uj - uk‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C ^ 2 * ‖uj - uk‖ ^ 2 := by ring
  have hc2 : c₀ ^ 2 ≤ ‖uj‖ ^ 2 := pow_le_pow_left₀ hc₀.le hl 2
  have hr0 : 0 ≤ |z.val.2.2 - w.val.2.2| ^ (2 * β) := Real.rpow_nonneg (abs_nonneg _) _
  have hlt' : c₀ ^ 2 < c₀ ^ 2 := by
    calc c₀ ^ 2 ≤ C ^ 2 * ‖uj - uk‖ ^ 2 := hc2.trans hsq
      _ ≤ C ^ 2 * (Kh * |z.val.2.2 - w.val.2.2| ^ (2 * β)) :=
          mul_le_mul_of_nonneg_left hH (sq_nonneg C)
      _ ≤ (C ^ 2 * Kh + 1) * |z.val.2.2 - w.val.2.2| ^ (2 * β) := by nlinarith
      _ < (C ^ 2 * Kh + 1) * q := mul_lt_mul_of_pos_left hpow hden
      _ = c₀ ^ 2 := by
          rw [hq]
          field_simp
  exact lt_irrefl _ hlt'

end Strip

end RiemannMasullo
