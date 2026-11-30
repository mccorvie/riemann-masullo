module

public import RiemannMasullo.Ch07_SchauderBasesZeta.Sec1a_Separation
import Mathlib.Analysis.MellinInversion
import RiemannMasullo.Ch05_ThetaZSpaces.Sec3b
import RiemannMasullo.Ch07_SchauderBasesZeta.Sec1a_ClearedDecay
import RiemannMasullo.ForMathlib.Analysis.Complex.GrowthBounds
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic

/-!
# The contour shift for the S-local θ (#7279)

Helpers for open problem #7279 (Theorem 7.1.2.3, proof, pp. 321–322, Theorem B.3.2.1, p. 606,
and Lemma 7.1.1.1, p. 313) that do not use the declarations of `Sec1a_Isolated.lean`. Only
`Sec1a_Isolated.lean` imports this file.

* The residue theorem on expanding rectangles for a cleared meromorphic function
  (`tendsto_residueSum_of_clearedDecay`), with heights at which a finite Euler product is bounded
  below (`exists_eulerProduct_heights`, Lemma 7.1.1.1).
* The Cauchy estimate for a residue (`norm_complexResidue_le_of_sphere`).
* Mellin inversion of the θ-profile (`sLocalTheta_eq_mellinInv`).
* The contour shift for the S-local θ at a nonpolar edge
  (`sLocalHomogeneousAdelicTheta_tendsto_jointResidueSum`), the remainder bounds on the edge
  (`sLocalIdelicZFunction_edgeIntegral_bounds`), and the jointly summed forms of Theorem 7.1.2.3:
  the expansion of a test with finitely many poles in the strip
  (`sLocalHomogeneousAdelicTheta_expansion_of_finite_poles`, p. 389).
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal Asymptotics

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

/-! ## Residues of germs and the cleared contour shift -/

/-- A meromorphic germ of nonnegative order has zero residue. -/
private theorem contour_complexResidue_eq_zero {f : ℂ → ℂ} {ρ : ℂ} (hf : MeromorphicAt f ρ)
    (h : 0 ≤ meromorphicOrderAt f ρ) : complexResidue f ρ = 0 := by
  have hg : AnalyticAt ℂ (toMeromorphicNFAt f ρ) ρ :=
    hf.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp h
  have he : f =ᶠ[𝓝[≠] ρ] fun z ↦ ((z - ρ) * toMeromorphicNFAt f ρ z) / (z - ρ) := by
    filter_upwards [hf.eq_nhdsNE_toMeromorphicNFAt, self_mem_nhdsWithin] with z hz hne
    rw [hz, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hne))]
  have hA : AnalyticAt ℂ (fun z ↦ (z - ρ) * toMeromorphicNFAt f ρ z) ρ := by fun_prop
  rw [complexResidue_congr_of_eventuallyEq he, complexResidue_div_sub hA]
  simp

/-- An entire function that is nonzero somewhere has no zeros on a punctured neighbourhood of
any point. -/
private theorem contour_eventually_ne_zero {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {z₀ : ℂ}
    (hz₀ : Q z₀ ≠ 0) (ρ : ℂ) : ∀ᶠ z in 𝓝[≠] ρ, Q z ≠ 0 := by
  have hA : AnalyticOnNhd ℂ Q univ := fun z _ ↦ hQ.analyticAt z
  rcases (hA ρ (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ ρ) h (mem_univ z₀)) hz₀
  · exact h

section Cleared

variable {Q Zf : ℂ → ℂ}

/-- The product of an entire function with a meromorphic one is meromorphic on `univ`. -/
private theorem contour_cleared_meromorphicOn (hQ : Differentiable ℂ Q)
    (hZ : ∀ z, MeromorphicAt Zf z) : MeromorphicOn (fun z ↦ Q z * Zf z) univ :=
  fun z _ ↦ (hQ.analyticAt z).meromorphicAt.mul (hZ z)

/-- The normal form of `Q * Zf` agrees with `Q * Zf` on punctured neighbourhoods. -/
private theorem contour_cleared_eq_nhdsNE (hQ : Differentiable ℂ Q)
    (hZ : ∀ z, MeromorphicAt Zf z) (ρ : ℂ) :
    toMeromorphicNFOn (fun z ↦ Q z * Zf z) univ =ᶠ[𝓝[≠] ρ] fun z ↦ Q z * Zf z :=
  (contour_cleared_meromorphicOn hQ hZ).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ ρ)

/-- The normal form of `Q * Zf` agrees with `Q * Zf` where `Zf` is analytic. -/
private theorem contour_cleared_apply (hQ : Differentiable ℂ Q)
    (hZ : ∀ z, MeromorphicAt Zf z) {z : ℂ} (hz : AnalyticAt ℂ Zf z) :
    toMeromorphicNFOn (fun z ↦ Q z * Zf z) univ z = Q z * Zf z := by
  have hQz := hQ.analyticAt z
  have hA : AnalyticAt ℂ (fun w ↦ Q w * Zf w) z := by fun_prop
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (contour_cleared_meromorphicOn hQ hZ) (mem_univ z),
    toMeromorphicNFAt_eq_self.2 hA.meromorphicNFAt]

/-- Near a point of an open strip, `Zf` is regular and the point stays in the strip. -/
private theorem contour_eventually_regular (hZ : ∀ z, MeromorphicAt Zf z) {a' b' : ℝ}
    {z : ℂ} (hz : z.re ∈ Ioo a' b') :
    ∀ᶠ w in 𝓝[≠] z, w.re ∈ Icc a' b' ∧ 0 ≤ meromorphicOrderAt Zf w := by
  have hstrip : ∀ᶠ w in 𝓝[≠] z, w.re ∈ Ioo a' b' :=
    nhdsWithin_le_nhds ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz)
  filter_upwards [hstrip, (hZ z).eventually_analyticAt] with w hw hwa
  exact ⟨Ioo_subset_Icc_self hw, hwa.meromorphicOrderAt_nonneg⟩

/-- A bound for `Q * Zf` at the regular points of a closed strip makes the normal form of
`Q * Zf` analytic on the open strip. -/
private theorem contour_cleared_analyticAt (hQ : Differentiable ℂ Q)
    (hZ : ∀ z, MeromorphicAt Zf z) {a' b' C : ℝ}
    (hC : ∀ z : ℂ, z.re ∈ Icc a' b' → 0 ≤ meromorphicOrderAt Zf z → ‖Q z * Zf z‖ ≤ C)
    {z : ℂ} (hz : z.re ∈ Ioo a' b') :
    AnalyticAt ℂ (toMeromorphicNFOn (fun z ↦ Q z * Zf z) univ) z := by
  have hNF := meromorphicNFOn_toMeromorphicNFOn (fun z ↦ Q z * Zf z) univ (mem_univ z)
  rw [← hNF.meromorphicOrderAt_nonneg_iff_analyticAt,
    meromorphicOrderAt_congr (contour_cleared_eq_nhdsNE hQ hZ z)]
  by_contra! hneg
  have hbig := (tendsto_norm_cobounded_atTop.comp
    (tendsto_cobounded_of_meromorphicOrderAt_neg hneg)).eventually_gt_atTop C
  obtain ⟨w, hw, hwC⟩ := ((contour_eventually_regular hZ hz).and hbig).exists
  exact (lt_irrefl C) (hwC.trans_le (hC w hw.1 hw.2))

/-- The bound for `‖z‖ ^ N * ‖Q z * Zf z‖` at regular points extends to the normal form on the
open strip. -/
private theorem contour_cleared_bound (hQ : Differentiable ℂ Q)
    (hZ : ∀ z, MeromorphicAt Zf z) {a' b' C₀ C : ℝ} {N : ℕ}
    (hC₀ : ∀ z : ℂ, z.re ∈ Icc a' b' → 0 ≤ meromorphicOrderAt Zf z → ‖Q z * Zf z‖ ≤ C₀)
    (hC : ∀ z : ℂ, z.re ∈ Icc a' b' → 0 ≤ meromorphicOrderAt Zf z →
      ‖z‖ ^ N * ‖Q z * Zf z‖ ≤ C)
    {z : ℂ} (hz : z.re ∈ Ioo a' b') :
    ‖z‖ ^ N * ‖toMeromorphicNFOn (fun z ↦ Q z * Zf z) univ z‖ ≤ C := by
  have hcont : ContinuousAt
      (fun w ↦ ‖w‖ ^ N * ‖toMeromorphicNFOn (fun z ↦ Q z * Zf z) univ w‖) z :=
    (continuous_norm.continuousAt.pow N).mul
      (contour_cleared_analyticAt hQ hZ hC₀ hz).continuousAt.norm
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))) ?_
  filter_upwards [contour_eventually_regular hZ hz, contour_cleared_eq_nhdsNE hQ hZ z]
    with w hw heq
  rw [heq]
  exact hC w hw.1 hw.2

/-- `r ^ (-σ)` is bounded on a compact interval of exponents. -/
private theorem contour_rpow_neg_le {r a' b' σ : ℝ} (hr : 0 < r) (hσ : σ ∈ Icc a' b') :
    r ^ (-σ) ≤ max (r ^ (-a')) (r ^ (-b')) := by
  rcases le_or_gt 1 r with h1 | h1
  · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hσ.1]))
  · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_ge hr h1.le (by linarith [hσ.2]))

/-- The cleared and twisted function `r^{-z} · NF(Q Zf)` is uniformly Schwartz on the strip. -/
private theorem contour_uniformlySchwartz (hQ : Differentiable ℂ Q)
    (hZ : ∀ z, MeromorphicAt Zf z) {a' b' r : ℝ} (hab : a' < b') (hr : 0 < r)
    (hdecay : ∀ N : ℕ, ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc a' b' → 0 ≤ meromorphicOrderAt Zf z →
      ‖z‖ ^ N * ‖Q z * Zf z‖ ≤ C) :
    UniformlySchwartzOnStrip
      (fun z ↦ (r : ℂ) ^ (-z) * toMeromorphicNFOn (fun z ↦ Q z * Zf z) univ z) a' b' := by
  obtain ⟨C₀, hC₀⟩ := hdecay 0
  have hC₀' : ∀ z : ℂ, z.re ∈ Icc a' b' → 0 ≤ meromorphicOrderAt Zf z →
      ‖Q z * Zf z‖ ≤ C₀ := fun z h1 h2 ↦ by simpa using hC₀ z h1 h2
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨hab, fun z hz ↦ ?_, fun ε hε _ N _ ↦ ?_⟩
  · exact (((differentiableAt_id.neg).const_cpow (Or.inl hr0)).mul
      (contour_cleared_analyticAt hQ hZ hC₀' hz).differentiableAt).differentiableWithinAt
  · obtain ⟨C, hC⟩ := hdecay N
    set M := max (r ^ (-a')) (r ^ (-b')) with hM
    have hM0 : 0 < M := lt_max_of_lt_left (Real.rpow_pos_of_pos hr _)
    refine ⟨M * max C 1, by positivity, ?_⟩
    have hy : ∀ᶠ y : ℝ in comap abs atTop, y ≠ 0 := by
      have : ∀ᶠ y : ℝ in comap abs atTop, 1 ≤ |y| :=
        tendsto_comap.eventually (eventually_ge_atTop 1)
      filter_upwards [this] with y hy h0
      rw [h0, abs_zero] at hy
      linarith
    filter_upwards [hy] with y hy0 σ hσ
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hzre : z.re = σ := by simp [z]
    have hzim : z.im = y := by simp [z]
    have hzs : z.re ∈ Ioo a' b' := by
      rw [hzre]; exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hG := contour_cleared_bound hQ hZ hC₀' hC hzs
    have hyz : |y| ≤ ‖z‖ := hzim ▸ Complex.abs_im_le_norm z
    have hy0' : 0 < |y| ^ N := pow_pos (abs_pos.mpr hy0) N
    have hGy : ‖toMeromorphicNFOn (fun z ↦ Q z * Zf z) univ z‖ ≤ max C 1 / |y| ^ N := by
      rw [le_div_iff₀ hy0']
      calc ‖toMeromorphicNFOn (fun z ↦ Q z * Zf z) univ z‖ * |y| ^ N
          ≤ ‖toMeromorphicNFOn (fun z ↦ Q z * Zf z) univ z‖ * ‖z‖ ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyz N) (norm_nonneg _)
        _ ≤ C := by rw [mul_comm]; exact hG
        _ ≤ max C 1 := le_max_left _ _
    have hrz : ‖(r : ℂ) ^ (-z)‖ ≤ M := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.neg_re, hzre]
      exact contour_rpow_neg_le hr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    change ‖(r : ℂ) ^ (-z) * toMeromorphicNFOn (fun z ↦ Q z * Zf z) univ z‖ ≤ _
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul hrz hGy (norm_nonneg _) hM0.le

end Cleared

/-! ### Heights -/

/-- Heights placed in the unit intervals `(|k| + K, |k| + K + 1)` with the sign of `k`
(negative for `k < 0`) satisfy the growth conditions of a slow-growth witness. -/
private theorem contour_heights {T : ℤ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ k : ℤ, (0 ≤ k → T k ∈ Ioo ((k : ℝ) + K) (k + K + 1)) ∧
      (k < 0 → T k ∈ Ioo ((k : ℝ) - K - 1) (k - K))) :
    Monotone (fun k : ℕ ↦ |T (k : ℤ)|) ∧ Monotone (fun k : ℕ ↦ |T (-(k : ℤ))|) ∧
    Tendsto (fun k : ℤ ↦ |T k|) (comap abs atTop) atTop ∧
    (∃ α : ℝ, 0 < α ∧ T =O[comap abs atTop] (fun k : ℤ ↦ |(k : ℝ)| ^ α)) ∧
    (∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ᶠ k : ℤ in comap abs atTop, c * |(k : ℝ)| ^ γ ≤ |T k|) ∧
    (∀ k : ℕ, 0 < k → T (-(k : ℤ)) < 0 ∧ 0 < T (k : ℤ)) := by
  have habs (k : ℤ) : |(k : ℝ)| + K < |T k| ∧ |T k| < |(k : ℝ)| + K + 1 := by
    rcases le_or_gt 0 k with hk | hk
    · have h := (hT k).1 hk
      have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonneg hk', abs_of_pos (by linarith [h.1])]
      exact ⟨h.1, h.2⟩
    · have h := (hT k).2 hk
      have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
      rw [abs_of_neg hk', abs_of_neg (by linarith [h.2])]
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hnat (k : ℕ) : |((k : ℤ) : ℝ)| = k := by simp
  have hneg (k : ℕ) : |((-(k : ℤ) : ℤ) : ℝ)| = k := by simp
  refine ⟨monotone_nat_of_le_succ fun k ↦ ?_, monotone_nat_of_le_succ fun k ↦ ?_, ?_, ?_, ?_,
    fun k hk ↦ ?_⟩
  · have h1 := (habs k).2
    have h2 := (habs ((k + 1 : ℕ) : ℤ)).1
    rw [hnat] at h1 h2
    have e : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    exact (h1.trans (by linarith)).le
  · have h1 := (habs (-(k : ℤ))).2
    have h2 := (habs (-((k + 1 : ℕ) : ℤ))).1
    rw [hneg] at h1 h2
    have e : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    exact (h1.trans (by linarith)).le
  · have hlim : Tendsto (fun k : ℤ ↦ |(k : ℝ)|) (comap abs atTop) atTop := by
      have := (tendsto_intCast_atTop_atTop (R := ℝ)).comp (tendsto_comap (f := abs) (x := atTop))
      exact this.congr fun k ↦ by simp
    exact tendsto_atTop_mono (fun k ↦ by linarith [(habs k).1]) hlim
  · refine ⟨1, one_pos, Asymptotics.IsBigO.of_bound (K + 2) ?_⟩
    have : ∀ᶠ k : ℤ in comap abs atTop, 1 ≤ |k| := tendsto_comap.eventually (eventually_ge_atTop 1)
    filter_upwards [this] with k hk
    have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_abs]
    nlinarith [(habs k).2]
  · exact ⟨1, 1, one_pos, one_pos, Eventually.of_forall fun k ↦ by
      rw [Real.rpow_one, one_mul]; linarith [(habs k).1]⟩
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    refine ⟨?_, ?_⟩
    · have h := (hT (-(k : ℤ))).2 (by omega)
      push_cast at h
      linarith [h.2]
    · have h := (hT (k : ℤ)).1 (by omega)
      push_cast at h
      linarith [h.1]

/-! ### The slow-growth witness and the contour shift -/

/-- The reciprocal of an entire function that is bounded below on height segments, with sides
of polynomial growth, witnesses slow growth near its poles. -/
private theorem contour_witness {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {a b σ₁ σ₂ K : ℝ}
    {T : ℤ → ℝ} (hab : a < b) (hK : 0 ≤ K)
    (hT : ∀ k : ℤ, (0 ≤ k → T k ∈ Ioo ((k : ℝ) + K) (k + K + 1)) ∧
      (k < 0 → T k ∈ Ioo ((k : ℝ) - K - 1) (k - K)))
    {c : ℝ} (hc : 0 < c)
    (hcT : ∀ k : ℤ, ∀ σ ∈ Icc a b, c ≤ ‖Q ((σ : ℂ) + (T k : ℂ) * Complex.I)‖)
    (hε₁ : 0 < σ₁ - a) (hε₁₂ : σ₁ - a < b - σ₂) (hε₂ : b - σ₂ < (b - a) / 2)
    (hside : ∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      Continuous (fun y : ℝ ↦ (Q ((σ : ℂ) + (y : ℂ) * Complex.I))⁻¹) ∧
        ∃ γ > (0 : ℝ), (fun y : ℝ ↦ (Q ((σ : ℂ) + (y : ℂ) * Complex.I))⁻¹) =O[comap abs atTop]
          (fun y : ℝ ↦ |y| ^ γ)) :
    WitnessesSlowGrowthNearPoles (fun z ↦ (Q z)⁻¹) a b T := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := contour_heights hK hT
  refine ⟨hab, ?_, h1, h2, h3, h4, h5, fun k ↦ ?_, ⟨1, 1 / c, one_pos, by positivity, ?_⟩,
    ⟨σ₁ - a, b - σ₂, hε₁, hε₁₂, hε₂, ?_⟩⟩
  · intro z _
    exact (hQ.analyticAt z).meromorphicAt.inv
  · set L : Set ℂ := (fun σ : ℝ ↦ (σ : ℂ) + (T k : ℂ) * Complex.I) '' Icc a b
    have hL : IsCompact L := isCompact_Icc.image (by fun_prop)
    have hU : IsOpen {z : ℂ | Q z ≠ 0} := isOpen_ne_fun hQ.continuous continuous_const
    have hLU : L ⊆ {z : ℂ | Q z ≠ 0} := by
      rintro _ ⟨σ, hσ, rfl⟩
      exact norm_ne_zero_iff.mp (hc.trans_le (hcT k σ hσ)).ne'
    obtain ⟨δ, hδ, hsub⟩ := hL.exists_cthickening_subset_open hU hLU
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hz1 : z.re ∈ Ioo a b := hz.1
    have hz2 : z.im ∈ Ioo (T k - δ) (T k + δ) := hz.2
    have hzL : z ∈ Metric.cthickening δ L := by
      refine Metric.mem_cthickening_of_dist_le z ((z.re : ℂ) + (T k : ℂ) * Complex.I) δ L
        ⟨z.re, Ioo_subset_Icc_self hz1, rfl⟩ ?_
      rw [Complex.dist_eq]
      have he : z - ((z.re : ℂ) + (T k : ℂ) * Complex.I) =
          ((z.im - T k : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub_lt_iff.mpr ⟨by linarith [hz2.2], by linarith [hz2.1]⟩).le
    exact ((hQ z).inv (hsub hzL)).differentiableWithinAt
  · intro k hk σ hσ
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    have hQc := hcT k σ (Ioo_subset_Icc_self hσ)
    show ‖(Q ((σ : ℂ) + (T k : ℂ) * Complex.I))⁻¹‖ ≤ 1 / c * |(k : ℝ)| ^ (1 : ℝ)
    rw [norm_inv, Real.rpow_one]
    calc ‖Q ((σ : ℂ) + (T k : ℂ) * Complex.I)‖⁻¹ ≤ c⁻¹ := inv_anti₀ hc hQc
      _ = 1 / c * 1 := by ring
      _ ≤ 1 / c * |(k : ℝ)| := mul_le_mul_of_nonneg_left hk1 (by positivity)
  · intro σ hσ
    have hσ' : σ ∈ ({σ₁, σ₂} : Set ℝ) := by
      rcases hσ with rfl | rfl <;> simp
    exact hside σ hσ'

/-- The traces of `1/Q` on two vertical lines where `Q` has no zeros and is eventually bounded
below are continuous and polynomially bounded. -/
private theorem contour_inv_traces {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {σ₁ σ₂ : ℝ}
    (hsideQ : ∀ σ ∈ ({σ₁, σ₂} : Set ℝ), ∀ y : ℝ, Q ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    (hsideQ' : ∃ c > (0 : ℝ), ∀ᶠ y : ℝ in comap abs atTop, ∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      c ≤ ‖Q ((σ : ℂ) + (y : ℂ) * Complex.I)‖) :
    ∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      Continuous (fun y : ℝ ↦ (Q ((σ : ℂ) + (y : ℂ) * Complex.I))⁻¹) ∧
        ∃ γ > (0 : ℝ), (fun y : ℝ ↦ (Q ((σ : ℂ) + (y : ℂ) * Complex.I))⁻¹) =O[comap abs atTop]
          (fun y : ℝ ↦ |y| ^ γ) := by
  obtain ⟨cs, hcs, hcs'⟩ := hsideQ'
  intro σ hσ'
  refine ⟨(hQ.continuous.comp (by fun_prop)).inv₀ (hsideQ σ hσ'), 1, one_pos, ?_⟩
  refine Asymptotics.IsBigO.of_bound cs⁻¹ ?_
  have h1 : ∀ᶠ y : ℝ in comap abs atTop, 1 ≤ |y| :=
    tendsto_comap.eventually (eventually_ge_atTop 1)
  filter_upwards [hcs', h1] with y hy hy1
  rw [norm_inv, Real.norm_eq_abs, Real.rpow_one, abs_abs]
  calc ‖Q ((σ : ℂ) + (y : ℂ) * Complex.I)‖⁻¹ ≤ cs⁻¹ := inv_anti₀ hcs (hy σ hσ')
    _ = cs⁻¹ * 1 := (mul_one _).symm
    _ ≤ cs⁻¹ * |y| := mul_le_mul_of_nonneg_left hy1 (by positivity)

/-- The residues of `r^{-z} G(z) / Q(z)` are those of `r^{-z} Zf`. They vanish where `Zf` is
regular, and, inside the strip where `r^{-z} G` is holomorphic, where `1/Q` is regular. -/
private theorem contour_residue_facts {Zf Q G : ℂ → ℂ} {a' b' r : ℝ}
    (hZ : ∀ z, MeromorphicNFAt Zf z) (hQ : Differentiable ℂ Q) {z₀ : ℂ} (hz₀ : Q z₀ ≠ 0)
    (hGeq : ∀ ρ, G =ᶠ[𝓝[≠] ρ] fun z ↦ Q z * Zf z)
    (hΦs : UniformlySchwartzOnStrip (fun z ↦ (r : ℂ) ^ (-z) * G z) a' b') (hr : 0 < r) :
    (∀ ρ, complexResidue (fun z ↦ (r : ℂ) ^ (-z) * G z * (Q z)⁻¹) ρ =
      complexResidue (fun z ↦ (r : ℂ) ^ (-z) * Zf z) ρ) ∧
    (∀ ρ, 0 ≤ meromorphicOrderAt Zf ρ →
      complexResidue (fun z ↦ (r : ℂ) ^ (-z) * Zf z) ρ = 0) ∧
    (∀ ρ : ℂ, ρ.re ∈ Ioo a' b' → 0 ≤ meromorphicOrderAt (fun z ↦ (Q z)⁻¹) ρ →
      complexResidue (fun z ↦ (r : ℂ) ^ (-z) * Zf z) ρ = 0) := by
  have hres (ρ : ℂ) : complexResidue (fun z ↦ (r : ℂ) ^ (-z) * G z * (Q z)⁻¹) ρ =
      complexResidue (fun z ↦ (r : ℂ) ^ (-z) * Zf z) ρ := by
    refine complexResidue_congr_of_eventuallyEq ?_
    filter_upwards [hGeq ρ, contour_eventually_ne_zero hQ hz₀ ρ] with z hz hQz
    rw [hz]
    field_simp
  have hr0 (z : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ (r : ℂ) ^ (-z)) z :=
    ((differentiable_id.neg).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))).analyticAt z
  refine ⟨hres, fun ρ hρ ↦ ?_, fun ρ hρre hρ ↦ ?_⟩
  · have hA : AnalyticAt ℂ Zf ρ := ((hZ ρ).meromorphicOrderAt_nonneg_iff_analyticAt).mp hρ
    have hA' : AnalyticAt ℂ (fun z ↦ (r : ℂ) ^ (-z) * Zf z) ρ := (hr0 ρ).fun_mul hA
    exact contour_complexResidue_eq_zero hA'.meromorphicAt hA'.meromorphicOrderAt_nonneg
  · have hΦa : AnalyticAt ℂ (fun z ↦ (r : ℂ) ^ (-z) * G z) ρ :=
      hΦs.2.1.analyticAt ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hρre)
    have hfm : MeromorphicAt (fun z ↦ (Q z)⁻¹) ρ := (hQ.analyticAt ρ).meromorphicAt.inv
    rw [← hres]
    refine contour_complexResidue_eq_zero (hΦa.meromorphicAt.fun_mul hfm) ?_
    rw [show meromorphicOrderAt (fun z ↦ (r : ℂ) ^ (-z) * G z * (Q z)⁻¹) ρ =
        meromorphicOrderAt (fun z ↦ (r : ℂ) ^ (-z) * G z) ρ +
          meromorphicOrderAt (fun z ↦ (Q z)⁻¹) ρ from
      meromorphicOrderAt_mul hΦa.meromorphicAt hfm]
    exact add_nonneg hΦa.meromorphicOrderAt_nonneg hρ

/-- Two finite sets give the same sum when the summand vanishes off their intersection. -/
private theorem contour_sum_eq {S₁ S₂ : Finset ℂ} {F : ℂ → ℂ}
    (h₁ : ∀ ρ ∈ S₂, ρ ∉ S₁ → F ρ = 0) (h₂ : ∀ ρ ∈ S₁, ρ ∉ S₂ → F ρ = 0) :
    ∑ ρ ∈ S₁, F ρ = ∑ ρ ∈ S₂, F ρ := by
  classical
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := S₂)) fun ρ hρ hρ₁ ↦
      h₁ ρ ((Finset.mem_union.mp hρ).resolve_left hρ₁) hρ₁,
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := S₁)) fun ρ hρ hρ₂ ↦
      h₂ ρ ((Finset.mem_union.mp hρ).resolve_right hρ₂) hρ₂]

/-- On the two sides, where `Zf` is regular and `Q` has no zeros, `r^{-z} G(z) / Q(z)` is
`r^{-z} Zf(z)`: the line integrals agree and `r^{-z} Zf` is integrable. -/
private theorem contour_side_facts {Zf Q G : ℂ → ℂ} {a' b' σ₁ σ₂ r : ℝ}
    (hZ : ∀ z, MeromorphicNFAt Zf z)
    (hGapp : ∀ z, AnalyticAt ℂ Zf z → G z = Q z * Zf z)
    (hΦs : UniformlySchwartzOnStrip (fun z ↦ (r : ℂ) ^ (-z) * G z) a' b')
    (ha' : a' < σ₁) (hσ : σ₁ < σ₂) (hb' : σ₂ < b')
    (hsideQ : ∀ σ ∈ ({σ₁, σ₂} : Set ℝ), ∀ y : ℝ, Q ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    (hside : ∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      Continuous (fun y : ℝ ↦ (Q ((σ : ℂ) + (y : ℂ) * Complex.I))⁻¹) ∧
        ∃ γ > (0 : ℝ), (fun y : ℝ ↦ (Q ((σ : ℂ) + (y : ℂ) * Complex.I))⁻¹) =O[comap abs atTop]
          (fun y : ℝ ↦ |y| ^ γ))
    (hsideZ : ∀ y : ℝ, 0 ≤ meromorphicOrderAt Zf ((σ₁ : ℂ) + (y : ℂ) * Complex.I))
    (hright : ∀ z : ℂ, σ₂ ≤ z.re → 0 ≤ meromorphicOrderAt Zf z) :
    (∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      Complex.VerticalIntegrable (fun z ↦ (r : ℂ) ^ (-z) * Zf z) σ) ∧
    ∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      verticalLineIntegral (fun z ↦ (r : ℂ) ^ (-z) * G z * (Q z)⁻¹) σ =
        verticalLineIntegral (fun z ↦ (r : ℂ) ^ (-z) * Zf z) σ := by
  have hZa (σ : ℝ) (hσ' : σ ∈ ({σ₁, σ₂} : Set ℝ)) (y : ℝ) :
      AnalyticAt ℂ Zf ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    refine (hZ _).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
    rcases hσ' with rfl | rfl
    · exact hsideZ y
    · exact hright _ (by simp)
  have hpt (σ : ℝ) (hσ' : σ ∈ ({σ₁, σ₂} : Set ℝ)) (y : ℝ) :
      (r : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) * G ((σ : ℂ) + (y : ℂ) * Complex.I) *
          (Q ((σ : ℂ) + (y : ℂ) * Complex.I))⁻¹ =
        (r : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) * Zf ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    have hQy := hsideQ σ hσ' y
    rw [hGapp _ (hZa σ hσ' y)]
    field_simp
  have hσab (σ : ℝ) (hσ' : σ ∈ ({σ₁, σ₂} : Set ℝ)) : σ ∈ Ioo a' b' := by
    rcases hσ' with rfl | rfl <;> constructor <;> linarith
  refine ⟨fun σ hσ' ↦ ?_, fun σ hσ' ↦ ?_⟩
  · have hI := verticalIntegrable_mul_of_polynomialGrowth (f := fun z ↦ (Q z)⁻¹) hΦs
      (hσab σ hσ') (hside σ hσ').1 (hside σ hσ').2
    unfold Complex.VerticalIntegrable at hI ⊢
    exact hI.congr (Eventually.of_forall fun y ↦ hpt σ hσ' y)
  · unfold verticalLineIntegral
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y ↦ hpt σ hσ' y)

/-- Paper: Theorem B.3.2.1, p. 606, for a cleared function. Let `Zf` be meromorphic in normal
form, with poles only at poles of `R`, and let `Q` be entire with `G = Q Zf` off a discrete set
and `r^{-z} G` Schwartz on the strip `a' < Re < b'`. If `Q` is bounded below on the two sides and
on the height segments, the residue sums of `r^{-z} Zf` over the poles of `R` converge to the
difference of the two normalized line integrals, which exist. -/
private theorem contour_tendsto_of_cleared {Zf R Q G : ℂ → ℂ} {a' b' σ₁ σ₂ σ₃ r K : ℝ}
    {T : ℤ → ℝ} (hZ : ∀ z, MeromorphicNFAt Zf z)
    (hZR : ∀ z, 0 ≤ meromorphicOrderAt R z → 0 ≤ meromorphicOrderAt Zf z)
    (hQ : Differentiable ℂ Q)
    (hGeq : ∀ ρ, G =ᶠ[𝓝[≠] ρ] fun z ↦ Q z * Zf z)
    (hGapp : ∀ z, AnalyticAt ℂ Zf z → G z = Q z * Zf z)
    (hΦs : UniformlySchwartzOnStrip (fun z ↦ (r : ℂ) ^ (-z) * G z) a' b')
    (ha' : a' < σ₁) (hσ : σ₁ < σ₂) (hb' : σ₂ < b') (hσ₃ : σ₂ ≤ σ₃) (hr : 0 < r)
    (hsideQ : ∀ σ ∈ ({σ₁, σ₂} : Set ℝ), ∀ y : ℝ, Q ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    (hsideQ' : ∃ c > (0 : ℝ), ∀ᶠ y : ℝ in comap abs atTop, ∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      c ≤ ‖Q ((σ : ℂ) + (y : ℂ) * Complex.I)‖)
    (hsideZ : ∀ y : ℝ, 0 ≤ meromorphicOrderAt Zf ((σ₁ : ℂ) + (y : ℂ) * Complex.I))
    (hright : ∀ z : ℂ, σ₂ ≤ z.re → 0 ≤ meromorphicOrderAt Zf z)
    (hK : 0 ≤ K)
    (hT : ∀ k : ℤ, (0 ≤ k → T k ∈ Ioo ((k : ℝ) + K) (k + K + 1)) ∧
      (k < 0 → T k ∈ Ioo ((k : ℝ) - K - 1) (k - K)))
    (hQT : ∃ c > (0 : ℝ), ∀ k : ℤ, ∀ σ ∈ Icc a' b',
      c ≤ ‖Q ((σ : ℂ) + (T k : ℂ) * Complex.I)‖)
    (poles : ℝ × ℝ → Finset ℂ)
    (hpoles : ∀ h ρ, ρ ∈ poles h ↔
      ρ.re ∈ Ioo σ₁ σ₃ ∧ ρ.im ∈ Ioo h.1 h.2 ∧ meromorphicOrderAt R ρ < 0) :
    (∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      Complex.VerticalIntegrable (fun z ↦ (r : ℂ) ^ (-z) * Zf z) σ) ∧
    Tendsto (fun k : ℕ ↦ ∑ ρ ∈ poles (T (-(k : ℤ)), T k),
        complexResidue (fun z ↦ (r : ℂ) ^ (-z) * Zf z) ρ) atTop
      (𝓝 ((verticalLineIntegral (fun z ↦ (r : ℂ) ^ (-z) * Zf z) σ₂ -
        verticalLineIntegral (fun z ↦ (r : ℂ) ^ (-z) * Zf z) σ₁) /
          (2 * (Real.pi : ℂ) * Complex.I))) := by
  set δ := min ((σ₁ - a') / 2) (min ((b' - σ₂) / 4) ((σ₂ - σ₁) / 2)) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ (σ₁ - a') / 2 := min_le_left _ _
  have hδ2 : δ ≤ (b' - σ₂) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (σ₂ - σ₁) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, hc, hcT⟩ := hQT
  have hside := contour_inv_traces hQ hsideQ hsideQ'
  have hW : WitnessesSlowGrowthNearPoles (fun z ↦ (Q z)⁻¹) (σ₁ - δ) (σ₂ + 2 * δ) T :=
    contour_witness hQ (by linarith) hK hT hc
      (fun k σ hσ' ↦ hcT k σ ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩)
      (by linarith) (by linarith) (by linarith) hside
  have hσ₁ : σ₁ - δ < σ₁ := by linarith
  have hσ₂ : σ₂ < σ₂ + 2 * δ := by linarith
  have hlim := tendsto_rectangleResidueSum hW (by linarith : a' < σ₁ - δ)
    (by linarith : σ₂ + 2 * δ < b') hΦs hσ₁ hσ hσ₂ hside (contour_heights hK hT).2.2.2.2.2
  obtain ⟨hres, hzeroZ, hzeroF⟩ := contour_residue_facts hZ hQ (hsideQ σ₁ (by simp) 0) hGeq
    hΦs hr
  obtain ⟨hVI, hVeq⟩ := contour_side_facts hZ hGapp hΦs ha' hσ hb' hsideQ hside hsideZ hright
  have hsum (k : ℕ) :
      ∑ ρ ∈ (finite_rectanglePoles (t₁ := T (-(k : ℤ))) (t₂ := T (k : ℤ)) hW.2.1 hσ₁
        hσ₂).toFinset, complexResidue (fun z ↦ (r : ℂ) ^ (-z) * G z * (Q z)⁻¹) ρ =
      ∑ ρ ∈ poles (T (-(k : ℤ)), T k), complexResidue (fun z ↦ (r : ℂ) ^ (-z) * Zf z) ρ := by
    rw [Finset.sum_congr rfl (fun ρ _ ↦ hres ρ)]
    refine contour_sum_eq (fun ρ hρ₂ hρ₁ ↦ ?_) (fun ρ hρ₁ hρ₂ ↦ ?_)
    · obtain ⟨hre, him, -⟩ := (hpoles _ ρ).mp hρ₂
      by_cases hlt : ρ.re < σ₂
      · refine hzeroF ρ ⟨by linarith [hre.1], by linarith⟩ (le_of_not_gt fun hneg ↦ hρ₁ ?_)
        exact (Set.Finite.mem_toFinset _).mpr ⟨⟨hre.1, hlt⟩, him, hneg⟩
      · exact hzeroZ ρ (hright ρ (le_of_not_gt hlt))
    · obtain ⟨hre, him, -⟩ := (Set.Finite.mem_toFinset _).mp hρ₁
      refine hzeroZ ρ (hZR ρ (le_of_not_gt fun hneg ↦ hρ₂ ?_))
      exact (hpoles _ ρ).mpr ⟨⟨hre.1, hre.2.trans_le hσ₃⟩, him, hneg⟩
  refine ⟨hVI, ?_⟩
  have hlim' := hlim.congr hsum
  rwa [hVeq σ₁ (by simp), hVeq σ₂ (by simp)] at hlim'

/-- The contour shift for the normal form `G` of `Q Zf`: the hypotheses on `G` of
`contour_tendsto_of_cleared` follow from a uniform cleared bound. -/
theorem tendsto_residueSum_of_clearedDecay {Zf R Q : ℂ → ℂ} {a' b' σ₁ σ₂ σ₃ r K : ℝ}
    {T : ℤ → ℝ} (hZ : ∀ z, MeromorphicNFAt Zf z)
    (hZR : ∀ z, 0 ≤ meromorphicOrderAt R z → 0 ≤ meromorphicOrderAt Zf z)
    (hQ : Differentiable ℂ Q)
    (hdecay : ∀ N : ℕ, ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc a' b' → 0 ≤ meromorphicOrderAt Zf z →
      ‖z‖ ^ N * ‖Q z * Zf z‖ ≤ C)
    (ha' : a' < σ₁) (hσ : σ₁ < σ₂) (hb' : σ₂ < b') (hσ₃ : σ₂ ≤ σ₃) (hr : 0 < r)
    (hsideQ : ∀ σ ∈ ({σ₁, σ₂} : Set ℝ), ∀ y : ℝ, Q ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    (hsideQ' : ∃ c > (0 : ℝ), ∀ᶠ y : ℝ in comap abs atTop, ∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      c ≤ ‖Q ((σ : ℂ) + (y : ℂ) * Complex.I)‖)
    (hsideZ : ∀ y : ℝ, 0 ≤ meromorphicOrderAt Zf ((σ₁ : ℂ) + (y : ℂ) * Complex.I))
    (hright : ∀ z : ℂ, σ₂ ≤ z.re → 0 ≤ meromorphicOrderAt Zf z)
    (hK : 0 ≤ K)
    (hT : ∀ k : ℤ, (0 ≤ k → T k ∈ Ioo ((k : ℝ) + K) (k + K + 1)) ∧
      (k < 0 → T k ∈ Ioo ((k : ℝ) - K - 1) (k - K)))
    (hQT : ∃ c > (0 : ℝ), ∀ k : ℤ, ∀ σ ∈ Icc a' b',
      c ≤ ‖Q ((σ : ℂ) + (T k : ℂ) * Complex.I)‖)
    (poles : ℝ × ℝ → Finset ℂ)
    (hpoles : ∀ h ρ, ρ ∈ poles h ↔
      ρ.re ∈ Ioo σ₁ σ₃ ∧ ρ.im ∈ Ioo h.1 h.2 ∧ meromorphicOrderAt R ρ < 0) :
    (∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      Complex.VerticalIntegrable (fun z ↦ (r : ℂ) ^ (-z) * Zf z) σ) ∧
    Tendsto (fun k : ℕ ↦ ∑ ρ ∈ poles (T (-(k : ℤ)), T k),
        complexResidue (fun z ↦ (r : ℂ) ^ (-z) * Zf z) ρ) atTop
      (𝓝 ((verticalLineIntegral (fun z ↦ (r : ℂ) ^ (-z) * Zf z) σ₂ -
        verticalLineIntegral (fun z ↦ (r : ℂ) ^ (-z) * Zf z) σ₁) /
          (2 * (Real.pi : ℂ) * Complex.I))) := by
  have hZm : ∀ z, MeromorphicAt Zf z := fun z ↦ (hZ z).meromorphicAt
  exact contour_tendsto_of_cleared hZ hZR hQ (contour_cleared_eq_nhdsNE hQ hZm)
    (fun z hz ↦ contour_cleared_apply hQ hZm hz)
    (contour_uniformlySchwartz hQ hZm (by linarith) hr hdecay) ha' hσ hb' hσ₃ hr hsideQ hsideQ'
    hsideZ hright hK hT hQT poles hpoles

/-! ### Finite Euler products and polynomials -/

section Euler

variable {ι : Type*} [Fintype ι]

/-- A finite product of factors `1 - a_i N_i^{-z}` is entire. -/
theorem differentiable_eulerProduct (a : ι → ℂ) (N : ι → ℕ) (hN : ∀ i, 1 < N i) :
    Differentiable ℂ (fun z : ℂ ↦ ∏ i, (1 - a i * ((N i : ℕ) : ℂ) ^ (-z))) := by
  have h (i : ι) : Differentiable ℂ (fun z : ℂ ↦ 1 - a i * ((N i : ℕ) : ℂ) ^ (-z)) :=
    (differentiable_const _).sub ((differentiable_const _).mul
      ((differentiable_id.neg).const_cpow (Or.inl (by exact_mod_cast (zero_lt_one.trans
        (hN i)).ne'))))
  exact Differentiable.fun_finsetProd (fun i _ ↦ h i)

/-- Off the imaginary axis, a finite product of factors `1 - a_i N_i^{-z}` with `a_i = 0` or
`‖a_i‖ = 1` is bounded below on every vertical line. -/
theorem exists_eulerProduct_lowerBound (a : ι → ℂ) (N : ι → ℕ) (hN : ∀ i, 1 < N i)
    (ha : ∀ i, a i = 0 ∨ ‖a i‖ = 1) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ c > (0 : ℝ), ∀ y : ℝ,
      c ≤ ‖∏ i, (1 - a i * ((N i : ℕ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)))‖ := by
  let c (i : ι) : ℝ := min 1 |((N i : ℕ) : ℝ) ^ (-σ) - 1|
  have hc (i : ι) : 0 < c i := by
    refine lt_min one_pos (abs_pos.mpr (sub_ne_zero.mpr ?_))
    intro h1
    have hN1 : (1 : ℝ) < (N i : ℝ) := by exact_mod_cast hN i
    rcases lt_or_gt_of_ne hσ with h | h
    · linarith [Real.one_lt_rpow hN1 (neg_pos.mpr h)]
    · linarith [Real.rpow_lt_one_of_one_lt_of_neg hN1 (neg_neg_of_pos h)]
  refine ⟨∏ i, c i, Finset.prod_pos fun i _ ↦ hc i, fun y ↦ ?_⟩
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ (hc i).le) fun i _ ↦ ?_
  rcases ha i with h0 | h1
  · rw [h0, zero_mul, sub_zero, norm_one]
    exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    have hpos : 0 < N i := zero_lt_one.trans (hN i)
    have hn : ‖a i * ((N i : ℕ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))‖ =
        ((N i : ℕ) : ℝ) ^ (-σ) := by
      rw [norm_mul, h1, one_mul, Complex.norm_natCast_cpow_of_pos hpos]
      simp
    have := abs_norm_sub_norm_le (1 : ℂ) (a i * ((N i : ℕ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)))
    rw [norm_one, hn, abs_sub_comm] at this
    exact this

/-- The factor `1 - u r` with `r ∈ [m, M]` and `0 < m` has norm at least
`max (m |Im u|) (1 - M max (Re u) 0)`. A copy of the private
`exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow_factor` of
`Ch07_SchauderBasesZeta/Sec1a.lean`. -/
private theorem contour_heights_factor
    (u : ℂ) {m M r : ℝ} (hm : 0 < m) (hr : r ∈ Icc m M) :
    max (m * |u.im|) (1 - M * max u.re 0) ≤ ‖1 - u * (r : ℂ)‖ := by
  have hr0 : 0 ≤ r := hm.le.trans hr.1
  refine max_le ?_ ?_
  · calc m * |u.im| ≤ r * |u.im| := mul_le_mul_of_nonneg_right hr.1 (abs_nonneg _)
      _ = |(1 - u * (r : ℂ)).im| := by
          simp [abs_mul, abs_of_nonneg hr0, mul_comm]
      _ ≤ ‖1 - u * (r : ℂ)‖ := Complex.abs_im_le_norm _
  · have h1 : r * u.re ≤ r * max u.re 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hr0
    have h2 : r * max u.re 0 ≤ M * max u.re 0 :=
      mul_le_mul_of_nonneg_right hr.2 (le_max_right _ _)
    calc 1 - M * max u.re 0 ≤ 1 - u.re * r := by nlinarith
      _ = (1 - u * (r : ℂ)).re := by simp
      _ ≤ ‖1 - u * (r : ℂ)‖ := Complex.re_le_norm _

/-- A copy of the private
`exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow_eventually_pos` of
`Ch07_SchauderBasesZeta/Sec1a.lean`. -/
private theorem contour_heights_eventually_pos
    (z : ℂ) {ω m M : ℝ} (hω : ω ≠ 0) (hm : 0 < m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < max (m * |(z * (Circle.exp (t * ω) : ℂ)).im|)
      (1 - M * max (z * (Circle.exp (t * ω) : ℂ)).re 0) := by
  have hc : Continuous (fun t : ℝ ↦ max (m * |(z * (Circle.exp (t * ω) : ℂ)).im|)
      (1 - M * max (z * (Circle.exp (t * ω) : ℂ)).re 0)) := by fun_prop
  by_cases h0 : 0 < max (m * |z.im|) (1 - M * max z.re 0)
  · have h0' : 0 < (fun t : ℝ ↦ max (m * |(z * (Circle.exp (t * ω) : ℂ)).im|)
        (1 - M * max (z * (Circle.exp (t * ω) : ℂ)).re 0)) 0 := by simpa using h0
    exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h0')
  · rw [not_lt, max_le_iff] at h0
    have him : z.im = 0 := by
      have := h0.1
      have : |z.im| ≤ 0 := by nlinarith [abs_nonneg z.im]
      exact abs_nonpos_iff.mp this
    have hre : 0 < z.re := by
      by_contra h
      rw [max_eq_right (not_lt.mp h)] at h0
      linarith [h0.2]
    have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (Real.pi / |ω|) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hI] with t ht
    apply lt_max_of_lt_left
    apply mul_pos hm
    apply abs_pos.mpr
    rw [Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, him, zero_mul, add_zero]
    refine mul_ne_zero hre.ne' ?_
    have hω' : 0 < |ω| := abs_pos.mpr hω
    have hlt : |t * ω| < Real.pi := by
      rw [abs_mul, abs_of_pos ht.1]
      have := ht.2
      rwa [lt_div_iff₀ hω'] at this
    intro hs
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [neg_abs_le (t * ω)])
      (lt_of_le_of_lt (le_abs_self _) hlt)] at hs
    exact (mul_ne_zero ht.1.ne' hω) hs

/-- Lemma 7.1.1.1, phase-shift form. A copy of the private
`exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow_phaseShift` of
`Ch07_SchauderBasesZeta/Sec1a.lean`. -/
private theorem contour_heights_phaseShift
    (a : ι → ℂ) (ω : ι → ℝ) (hω : ∀ i, ω i ≠ 0) (m M : ι → ℝ)
    (hm : ∀ i, 0 < m i) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → Circle, ∃ t ∈ Ioo (0 : ℝ) 1, ∀ r : ι → ℝ,
      (∀ i, r i ∈ Icc (m i) (M i)) →
      c ≤ ‖∏ i, (1 - a i * (x i : ℂ) * (Circle.exp (t * ω i) : ℂ) * (r i : ℂ))‖ := by
  classical
  let h (i : ι) (u : ℂ) : ℝ := max (m i * |u.im|) (1 - M i * max u.re 0)
  let Q (t : ℝ) (x : ι → Circle) : ℝ :=
    ∏ i, h i (a i * (x i : ℂ) * (Circle.exp (t * ω i) : ℂ))
  have hQ (t : ℝ) : Continuous (Q t) := by
    dsimp [Q, h]
    fun_prop
  have hshift (x : ι → Circle) : ∃ t ∈ Ioo (0 : ℝ) 1, 0 < Q t x := by
    have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨t, ht, hf⟩ := (hI.and (eventually_all.mpr fun i ↦
      contour_heights_eventually_pos (a i * x i) (M := M i) (hω i) (hm i))).exists
    exact ⟨t, ht, Finset.prod_pos fun i _ ↦ hf i⟩
  choose t ht hpos using hshift
  let d (x : ι → Circle) := Q (t x) x / 2
  let U (x : ι → Circle) := {y | d x < Q (t x) y}
  have hU (x) : U x ∈ 𝓝 x :=
    (isOpen_lt continuous_const (hQ (t x))).mem_nhds (half_lt_self (hpos x))
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover U hU
  have cover (y : ι → Circle) : ∃ x ∈ s, y ∈ U x := by
    have : y ∈ ⋃ x ∈ s, U x := hs ▸ mem_univ y
    simpa only [mem_iUnion, exists_prop] using this
  obtain ⟨x, hx, _⟩ := cover 1
  obtain ⟨z, _, hz⟩ := s.exists_min_image d ⟨x, hx⟩
  refine ⟨d z, half_pos (hpos z), fun y ↦ ?_⟩
  obtain ⟨x, hx, hy⟩ := cover y
  refine ⟨t x, ht x, fun r hr ↦ (hz x hx).trans ((le_of_lt hy).trans ?_)⟩
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ le_max_of_le_left (mul_nonneg (hm i).le (abs_nonneg _)))
    fun i _ ↦ contour_heights_factor _ (hm i) (hr i)

/-- Paper: Lemma 7.1.1.1, p. 313. In every unit interval of heights `(n, n + 1)` there is a
height at which a finite product of factors `1 - a_i N_i^{-z}` is bounded below, uniformly in `n`
and on a closed vertical strip. -/
theorem exists_eulerProduct_heights (a : ι → ℂ) (N : ι → ℕ) (hN : ∀ i, 1 < N i) (lo hi : ℝ) :
    ∃ c > (0 : ℝ), ∀ n : ℤ, ∃ t ∈ Ioo (0 : ℝ) 1, ∀ σ ∈ Icc lo hi,
      c ≤ ‖∏ i, (1 - a i * ((N i : ℕ) : ℂ) ^ (-((σ : ℂ) + ((n + t : ℝ) : ℂ) * Complex.I)))‖ := by
  let q (i : ι) : ℝ := (N i : ℝ)
  have hq1 (i : ι) : 1 < q i := by dsimp only [q]; exact_mod_cast hN i
  let ω (i : ι) : ℝ := -Real.log (q i)
  have hω (i : ι) : ω i ≠ 0 := neg_ne_zero.mpr (Real.log_pos (hq1 i)).ne'
  have hpow (σ y : ℝ) (i : ι) :
      ((N i : ℕ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) =
        (Circle.exp (y * ω i) : ℂ) * ((q i ^ (-σ) : ℝ) : ℂ) := by
    have hq : ((N i : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (hN i)).ne'
    rw [Complex.cpow_def_of_ne_zero hq, ← Complex.natCast_log, Circle.coe_exp,
      Real.rpow_def_of_pos (zero_lt_one.trans (hq1 i)), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [ω, q]
    push_cast
    ring
  obtain ⟨c, hc, hshift⟩ := contour_heights_phaseShift a ω hω (fun i ↦ q i ^ (-hi))
    (fun i ↦ q i ^ (-lo)) (fun i ↦ Real.rpow_pos_of_pos (zero_lt_one.trans (hq1 i)) _)
  refine ⟨c, hc, fun n ↦ ?_⟩
  obtain ⟨t, ht, hbound⟩ := hshift (fun i ↦ Circle.exp (n * ω i))
  refine ⟨t, ht, fun σ hσ ↦ ?_⟩
  have hr (i : ι) : q i ^ (-σ) ∈ Icc (q i ^ (-hi)) (q i ^ (-lo)) :=
    ⟨Real.rpow_le_rpow_of_exponent_le (hq1 i).le (by linarith [hσ.2]),
      Real.rpow_le_rpow_of_exponent_le (hq1 i).le (by linarith [hσ.1])⟩
  convert hbound (fun i ↦ q i ^ (-σ)) hr using 4 with i
  rw [hpow, add_mul, Circle.exp_add, Circle.coe_mul]
  ring

end Euler

/-- Heights in the unit intervals `(|k| + K, |k| + K + 1)` (with the sign of `k`) at which
`Q = P E` is bounded below on a closed strip, from heights for `E` in every interval `(n, n+1)`
and a lower bound for `P` outside a disc. -/
theorem exists_heights_lowerBound_mul {Q P E : ℂ → ℂ} {lo hi R₀ cP cE : ℝ}
    (hQ : ∀ z, Q z = P z * E z) (hcP : 0 < cP) (hP : ∀ z, R₀ ≤ ‖z‖ → cP ≤ ‖P z‖)
    (hcE : 0 < cE) (hE : ∀ n : ℤ, ∃ t ∈ Ioo (0 : ℝ) 1, ∀ σ ∈ Icc lo hi,
      cE ≤ ‖E ((σ : ℂ) + ((n + t : ℝ) : ℂ) * Complex.I)‖) :
    ∃ (T : ℤ → ℝ) (K : ℝ), 0 ≤ K ∧
      (∀ k : ℤ, (0 ≤ k → T k ∈ Ioo ((k : ℝ) + K) (k + K + 1)) ∧
        (k < 0 → T k ∈ Ioo ((k : ℝ) - K - 1) (k - K))) ∧
      ∃ c > (0 : ℝ), ∀ k : ℤ, ∀ σ ∈ Icc lo hi, c ≤ ‖Q ((σ : ℂ) + (T k : ℂ) * Complex.I)‖ := by
  choose t ht hEt using hE
  set K₀ : ℕ := ⌈max R₀ 0⌉₊ with hK₀
  let n : ℤ → ℤ := fun k ↦ if 0 ≤ k then k + K₀ else k - K₀ - 1
  let T : ℤ → ℝ := fun k ↦ ((n k : ℤ) : ℝ) + t (n k)
  have hT : ∀ k : ℤ, (0 ≤ k → T k ∈ Ioo ((k : ℝ) + K₀) (k + K₀ + 1)) ∧
      (k < 0 → T k ∈ Ioo ((k : ℝ) - K₀ - 1) (k - K₀)) := by
    intro k
    have h1 := ht (n k)
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · have hn : ((n k : ℤ) : ℝ) = (k : ℝ) + K₀ := by simp [n, hk]
      exact ⟨by simp only [T]; linarith [h1.1], by simp only [T]; linarith [h1.2]⟩
    · have hn : ((n k : ℤ) : ℝ) = (k : ℝ) - K₀ - 1 := by simp [n, not_le.mpr hk]
      exact ⟨by simp only [T]; linarith [h1.1], by simp only [T]; linarith [h1.2]⟩
  have hR₀ : R₀ ≤ (K₀ : ℝ) := (le_max_left R₀ 0).trans (Nat.le_ceil _)
  have hlarge (k : ℤ) : R₀ ≤ |T k| := by
    rcases le_or_gt 0 k with hk | hk
    · have h := ((hT k).1 hk).1
      have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_pos (by linarith)]
      linarith
    · have h := ((hT k).2 hk).2
      have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
      rw [abs_of_neg (by linarith)]
      linarith
  refine ⟨T, K₀, Nat.cast_nonneg _, hT, cP * cE, mul_pos hcP hcE, fun k σ hσ ↦ ?_⟩
  have hz : R₀ ≤ ‖(σ : ℂ) + (T k : ℂ) * Complex.I‖ := by
    refine (hlarge k).trans ?_
    have := Complex.abs_im_le_norm ((σ : ℂ) + (T k : ℂ) * Complex.I)
    simpa using this
  rw [hQ, norm_mul]
  exact mul_le_mul (hP _ hz) (hEt (n k) σ hσ) hcE.le (hcP.le.trans (hP _ hz))

/-- On two vertical lines, `P E` is eventually bounded below when `P` is bounded below outside a
disc and `E` is bounded below on both lines. -/
theorem exists_lowerBound_mul_verticalLines {P E : ℂ → ℂ} {σ₁ σ₂ R₀ cP c₁ c₂ : ℝ} (hcP : 0 < cP)
    (hP : ∀ z, R₀ ≤ ‖z‖ → cP ≤ ‖P z‖) (hc₁ : 0 < c₁)
    (hE₁ : ∀ y : ℝ, c₁ ≤ ‖E ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖) (hc₂ : 0 < c₂)
    (hE₂ : ∀ y : ℝ, c₂ ≤ ‖E ((σ₂ : ℂ) + (y : ℂ) * Complex.I)‖) :
    ∃ c > (0 : ℝ), ∀ᶠ y : ℝ in comap abs atTop, ∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      c ≤ ‖P ((σ : ℂ) + (y : ℂ) * Complex.I) * E ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
  refine ⟨cP * min c₁ c₂, mul_pos hcP (lt_min hc₁ hc₂), ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop R₀)] with y hy σ hσ
  have hz : R₀ ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ := by
    refine hy.trans ?_
    have := Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
    simpa using this
  have hEσ : min c₁ c₂ ≤ ‖E ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
    rcases hσ with rfl | rfl
    · exact (min_le_left _ _).trans (hE₁ y)
    · exact (min_le_right _ _).trans (hE₂ y)
  rw [norm_mul]
  exact mul_le_mul (hP _ hz) hEσ (le_min hc₁.le hc₂.le) (hcP.le.trans (hP _ hz))

/-! ### The Cauchy estimate for a residue -/

/-- The residue of a function holomorphic on a punctured closed disc is its normalized integral
over the boundary circle, hence bounded by the radius times a bound on the circle. -/
theorem norm_complexResidue_le_of_sphere {g : ℂ → ℂ} {z₀ : ℂ} {δ C : ℝ} (hδ : 0 < δ)
    (hg : ∀ w ∈ Metric.closedBall z₀ δ, w ≠ z₀ → DifferentiableAt ℂ g w)
    (hC : ∀ w ∈ Metric.sphere z₀ δ, ‖g w‖ ≤ C) : ‖complexResidue g z₀‖ ≤ δ * C := by
  have hconst : ∀ r ∈ Ioo (0 : ℝ) δ, circleIntegral g z₀ r = circleIntegral g z₀ δ := by
    intro r hr
    symm
    apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr.1 hr.2.le
      Set.countable_empty
    · intro w hw
      have hw0 : w ≠ z₀ := by
        rintro rfl
        exact hw.2 (Metric.mem_ball_self hr.1)
      exact (hg w hw.1 hw0).continuousAt.continuousWithinAt
    · intro w hw
      have hw0 : w ≠ z₀ := by
        rintro rfl
        exact hw.1.2 (Metric.mem_closedBall_self hr.1.le)
      exact hg w (Metric.ball_subset_closedBall hw.1.1) hw0
  have hres : complexResidue g z₀ = circleIntegral g z₀ δ / (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold complexResidue
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [hconst r hr]
  have h2pi : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg
      Real.pi_pos.le, Complex.norm_two]
  rw [hres, norm_div, h2pi, div_le_iff₀ (by positivity)]
  calc ‖circleIntegral g z₀ δ‖ ≤ 2 * Real.pi * δ * C :=
        circleIntegral.norm_integral_le_of_norm_le_const hδ.le hC
    _ = δ * C * (2 * Real.pi) := by ring

section Sep

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "Tests" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "normₛ" => sIdeleQuotientNorm F S
local notation "chart(" χ ")" => quasiCharacterNormTwist (G := Jₛ) normₛ
  (isProperMap_sIdeleQuotientNorm F S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
local notation "Places" => InfinitePlace F ⊕ S
local notation "ρ(" χ ")" => fun z : ℂ ↦ sLocalRhoFactor (chart(χ) z)
local notation "Z(" χ ", " f ")" => fun z : ℂ ↦ sLocalIdelicZFunction f (chart(χ) z)
local notation "θ(" χ ")" => sLocalHomogeneousAdelicTheta F S (sLocalNormOneQuotientMeasure F S)
  (ContinuousMonoidHom.comp χ (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ : (normₛ).ker →ₜ* Jₛ))

local instance sec1aContourNormOneMeasurableSpace : MeasurableSpace (normₛ).ker := borel _
local instance sec1aContourNormOneHaar : (sLocalNormOneQuotientMeasure F S).IsHaarMeasure :=
  (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1

/-! ## Mellin inversion of the θ-profile -/

open Classical in
/-- Paper: Equation (3.3.1.25), p. 134. The finite clearing factor as a product of factors
`1 - a_v q_v^{-z}`, with `a_v` the local phase at unramified places and `0` at ramified ones. -/
theorem sLocalFiniteEulerClearing_eq_prod (χ : PontryaginDual Jₛ) (z : ℂ) :
    sLocalFiniteEulerClearing χ z = ∏ v : S,
      (1 - (if SLocalUnramifiedAt χ v then sLocalUniformizerPhase χ v else 0) *
        ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z)) := by
  rw [sLocalFiniteEulerClearing_eq]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- The logarithm identifies the positive-real Haar integral with the Mellin integral. A copy of
the private `sLocalIdelicZFunction_entire_iff_theta_exponentialDecay_mellin` of
`Ch05_ThetaZSpaces/Sec3b.lean`. -/
private theorem contour_positiveRealHaar_mellin (p : ℝ → ℂ) (s : ℂ) :
    (∫ t : ℝ≥0ˣ, p (Real.log (t.val : ℝ)) * (((t.val : ℝ) : ℂ) ^ s) ∂positiveRealHaar) =
      mellin (fun t ↦ p (Real.log t)) s := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let e : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  have he (x : ℝ) : (e x).val = (Real.exp x).toNNReal := by
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (Real.exp_pos x).le).symm
  have hm : positiveRealHaar = volume.map e := by
    apply congrArg (fun a : ℝ → ℝ≥0ˣ ↦ volume.map a)
    funext x
    exact Units.ext (he x).symm
  rw [hm, e.measurableEmbedding.integral_map, mellin, ← integral_comp_exp]
  apply integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [he, Real.coe_toNNReal _ (Real.exp_pos x).le, Real.log_exp, Complex.real_smul,
    smul_eq_mul]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  simp only [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  rw [mul_comm (p x)]
  congr 2
  ring

/-- Paper: Theorem 3.3.1.1(3), p. 129. If `θ(f)(g) = χ(g)⁻¹ p(log |g|)`, then `Z(f, s)` is the
Mellin transform of `t ↦ p(log t)` on `Re s > 0`. Adapted from the private
`sLocalIdelicZFunction_entire_iff_theta_exponentialDecay_radial` of
`Ch05_ThetaZSpaces/Sec3b.lean`. -/
private theorem contour_zeta_eq_mellin (χ : PontryaginDual Jₛ) (f : Tests) (p : ℝ → ℂ)
    (hp : ∀ g : Jₛ, θ(χ) f g = (χ g : ℂ)⁻¹ * p (Real.log ((normₛ g).val : ℝ)))
    (s : ℂ) (hs : 0 < s.re) :
    sLocalIdelicZFunction f (chart(χ) s) = mellin (fun t ↦ p (Real.log t)) s := by
  obtain ⟨τ, hτ⟩ := exists_sIdeleNorm_section (F := F) (S := S)
  have hpos : ∃ (ψ : PontryaginDual Jₛ), ∃ z ∈ Complex.re ⁻¹' Ioi (0 : ℝ),
      chart(χ) s = chart(ψ) z := ⟨χ, s, hs, rfl⟩
  rw [sLocalIdelicZFunction_eq_integral _ hpos, ← sLocalThetaMellinIntegral_eq_zeta _ hpos,
    ← sLocalRadialMellinIntegral_eq_theta τ hτ _ χ s hs, ← contour_positiveRealHaar_mellin]
  apply integral_congr_ae (.of_forall fun t ↦ ?_)
  let g : Jₛ := QuotientGroup.mk (τ t)
  have ht : normₛ g = t := (sIdeleQuotientNorm_mk F S (τ t)).trans (hτ t)
  change θ(χ) f g * ((χ g : ℂ) * (((normₛ g).val : ℝ) : ℂ) ^ s) = _
  rw [hp, ht]
  field_simp [Circle.coe_ne_zero]

/-- The inverse Mellin transform at `r` is the normalized vertical line integral of
`r^{-z} F(z)`. -/
theorem mellinInv_eq_verticalLineIntegral (F' : ℂ → ℂ) (σ r : ℝ) :
    mellinInv σ F' r = verticalLineIntegral (fun z ↦ (r : ℂ) ^ (-z) * F' z) σ /
      (2 * (Real.pi : ℂ) * Complex.I) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have key (X : ℂ) : ((1 / (2 * Real.pi) : ℝ) : ℂ) * X =
      Complex.I * X / (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
  unfold mellinInv verticalLineIntegral
  rw [Complex.real_smul]
  simp only [smul_eq_mul]
  exact key _

/-- Paper: Proposition 2.3.1.4(1), p. 105. Along a norm section `τ`, the profile
`p(x) = χ(τ(e^x)) θ(f)(τ(e^x))` determines θ: `θ(f)(g) = χ(g)⁻¹ p(log |g|)`. -/
private theorem contour_theta_profile (χ : PontryaginDual Jₛ) (f : Tests)
    (τ : ℝ≥0ˣ →ₜ* (SAdeleRing F S)ˣ)
    (hnorm : ∀ t : ℝ≥0ˣ, normₛ (QuotientGroup.mk (τ t) : Jₛ) = t)
    (e : ℝ → ℝ≥0ˣ) (he : ∀ x : ℝ, (((e x).val : ℝ≥0) : ℝ) = Real.exp x) (g : Jₛ) :
    θ(χ) f g = (χ g : ℂ)⁻¹ * ((χ (QuotientGroup.mk (τ (e (Real.log ((normₛ g).val : ℝ))))) : ℂ) *
      θ(χ) f (QuotientGroup.mk (τ (e (Real.log ((normₛ g).val : ℝ)))))) := by
  have het : e (Real.log ((normₛ g).val : ℝ)) = normₛ g := by
    apply Units.ext
    apply NNReal.eq
    rw [he]
    exact Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt _))
  rw [het]
  set g₀ : Jₛ := QuotientGroup.mk (τ (normₛ g)) with hg₀def
  have hg₀ : normₛ g₀ = normₛ g := hnorm _
  let h : (normₛ).ker := ⟨g * g₀⁻¹, by
    change normₛ (g * g₀⁻¹) = 1
    rw [map_mul, map_inv, hg₀, mul_inv_cancel]⟩
  have hhg : h.val⁻¹ * g = g₀ := by
    change (g * g₀⁻¹)⁻¹ * g = g₀
    group
  have key := sLocalHomogeneousAdelicTheta_homogeneous F S (sLocalNormOneQuotientMeasure F S)
    (ContinuousMonoidHom.comp χ (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ :
      (normₛ).ker →ₜ* Jₛ)) f h g
  rw [hhg] at key
  rw [key]
  have hω : (((ContinuousMonoidHom.comp χ (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ :
      (normₛ).ker →ₜ* Jₛ)) h : Circle) : ℂ) = (χ g : ℂ) * (χ g₀ : ℂ)⁻¹ := by
    change ((χ (g * g₀⁻¹) : Circle) : ℂ) = _
    rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv]
  have h1 : (χ g : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h2 : (χ g₀ : ℂ) ≠ 0 := Circle.coe_ne_zero _
  refine (?_ : _ = (χ g : ℂ)⁻¹ * ((χ g₀ : ℂ) * (((χ g : ℂ) * (χ g₀ : ℂ)⁻¹) * θ(χ) f g))).trans
    (congrArg (fun w ↦ (χ g : ℂ)⁻¹ * ((χ g₀ : ℂ) * (w * θ(χ) f g))) hω.symm)
  field_simp

/-- Paper: Theorem 3.3.1.1(3), p. 129. The θ-profile is Mellin convergent on `Re = σ > 0`. -/
private theorem contour_mellinConvergent (χ : PontryaginDual Jₛ) (f : Tests)
    (τ : ℝ≥0ˣ →ₜ* (SAdeleRing F S)ˣ) (hτ : RightInverse τ (sIdeleNorm F S))
    (hnorm : ∀ t : ℝ≥0ˣ, normₛ (QuotientGroup.mk (τ t) : Jₛ) = t)
    (e : ℝ ≃ₜ ℝ≥0ˣ) (he : ∀ x : ℝ, (((e x).val : ℝ≥0) : ℝ) = Real.exp x) (p : ℝ → ℂ)
    (hp : ∀ g : Jₛ, θ(χ) f g = (χ g : ℂ)⁻¹ * p (Real.log ((normₛ g).val : ℝ)))
    {σ : ℝ} (hσ : 0 < σ) :
    MellinConvergent (fun t ↦ p (Real.log t)) σ := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have hI := sLocalRadialMellinIntegral_integrable τ hτ f χ (σ : ℂ) (by simpa using hσ)
  have hm : positiveRealHaar = volume.map e := by
    apply congrArg (fun a : ℝ → ℝ≥0ˣ ↦ volume.map a)
    funext x
    apply Units.ext
    apply NNReal.eq
    rw [he]
    exact Real.coe_toNNReal _ (Real.exp_pos x).le
  rw [hm, e.measurableEmbedding.integrable_map_iff] at hI
  have hrad (x : ℝ) : (θ(χ) f (QuotientGroup.mk (τ (e x))) *
      chart(χ) (σ : ℂ) (QuotientGroup.mk (τ (e x)))) =
      p x * ((Real.exp x : ℝ) : ℂ) ^ (σ : ℂ) := by
    have hc : chart(χ) (σ : ℂ) (QuotientGroup.mk (τ (e x))) =
        (χ (QuotientGroup.mk (τ (e x))) : ℂ) *
          ((((normₛ (QuotientGroup.mk (τ (e x)) : Jₛ)).val : ℝ) : ℂ) ^ (σ : ℂ)) := rfl
    rw [hc, hp, hnorm, he, Real.log_exp]
    field_simp [Circle.coe_ne_zero]
  have hint : Integrable (fun x : ℝ ↦ p x * ((Real.exp x : ℝ) : ℂ) ^ (σ : ℂ)) :=
    hI.congr (Eventually.of_forall hrad)
  have h2 := (integrableOn_comp_log_Ioi_zero
    (fun x : ℝ ↦ p x * ((Real.exp x : ℝ) : ℂ) ^ (σ : ℂ))).mpr hint
  refine h2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  simp only [Real.exp_log ht0]
  rw [Complex.real_smul, smul_eq_mul, Complex.cpow_sub _ _ ht0', Complex.cpow_one]
  push_cast
  field_simp

/-- Paper: Theorem 7.1.2.3, proof, p. 321. Mellin inversion of the θ-profile: on a vertical line
`Re = σ > 0` on which the Z-function is integrable, `θ(f)(g)` is the conjugate character at `g`
times the inverse Mellin transform of `Z(f, ·)` at `|g|`. -/
theorem sLocalTheta_eq_mellinInv (χ : PontryaginDual Jₛ) (f : Tests) {σ : ℝ}
    (hσ : 0 < σ)
    (hZint : Complex.VerticalIntegrable (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) σ)
    (g : Jₛ) :
    θ(χ) f g = star (χ g : ℂ) *
      mellinInv σ (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) ((normₛ g).val : ℝ) := by
  obtain ⟨τ, hτ⟩ := exists_sIdeleNorm_section (F := F) (S := S)
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let e : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  have he (x : ℝ) : (((e x).val : ℝ≥0) : ℝ) = Real.exp x := rfl
  let p : ℝ → ℂ := fun x ↦
    (χ (QuotientGroup.mk (τ (e x))) : ℂ) * θ(χ) f (QuotientGroup.mk (τ (e x)))
  have hnorm (t : ℝ≥0ˣ) : normₛ (QuotientGroup.mk (τ t) : Jₛ) = t :=
    (sIdeleQuotientNorm_mk F S (τ t)).trans (hτ t)
  have hp : ∀ g : Jₛ, θ(χ) f g = (χ g : ℂ)⁻¹ * p (Real.log ((normₛ g).val : ℝ)) :=
    contour_theta_profile χ f τ hnorm e he
  have hpc : Continuous p := by
    have h1 : Continuous fun x : ℝ ↦ (QuotientGroup.mk (τ (e x)) : Jₛ) :=
      QuotientGroup.continuous_mk.comp (τ.continuous.comp e.continuous)
    exact (continuous_subtype_val.comp (χ.continuous.comp h1)).mul ((θ(χ) f).continuous.comp h1)
  have hZP : ∀ s : ℂ, 0 < s.re →
      sLocalIdelicZFunction f (chart(χ) s) = mellin (fun t ↦ p (Real.log t)) s :=
    fun s hs ↦ contour_zeta_eq_mellin χ f p hp s hs
  have hconv : MellinConvergent (fun t ↦ p (Real.log t)) σ :=
    contour_mellinConvergent χ f τ hτ hnorm e he p hp hσ
  have hVI : Complex.VerticalIntegrable (mellin (fun t ↦ p (Real.log t))) σ := by
    unfold Complex.VerticalIntegrable at hZint ⊢
    refine hZint.congr (Eventually.of_forall fun y ↦ ?_)
    exact hZP _ (by simpa using hσ)
  have hr : (0 : ℝ) < ((normₛ g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hinv := mellinInv_mellin_eq σ (fun t ↦ p (Real.log t)) hr hconv hVI
    (hpc.continuousAt.comp (Real.continuousAt_log hr.ne'))
  have hZinv : mellinInv σ (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) ((normₛ g).val : ℝ) =
      mellinInv σ (mellin (fun t ↦ p (Real.log t))) ((normₛ g).val : ℝ) := by
    unfold mellinInv
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only
    rw [hZP _ (by simpa using hσ)]
  have hstar : star (χ g : ℂ) = (χ g : ℂ)⁻¹ := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rfl
  rw [hstar, hZinv, hinv, hp g]

/-! ## The contour shift and the jointly summed expansion

The contour shift at a nonpolar edge, along heights at which the finite Euler product is bounded
below (`sLocalHomogeneousAdelicTheta_tendsto_jointResidueSum`), the two remainder bounds on the
edge (`sLocalIdelicZFunction_edgeIntegral_bounds`), and the expansion of a test with finitely many
poles in the strip (`sLocalHomogeneousAdelicTheta_expansion_of_finite_poles`). These are the joint
forms of Theorem 7.1.2.3 that the contour argument of p. 322 gives (ERRATA I210); the separately
summed expansion is in `Sec1a_Isolated.lean`. -/


/-- The cleared contour data for one test at a nonpolar edge: an entire clearing function
`Q = P E` (the clearing polynomial times the finite clearing factor), an abscissa
`σ₂ ∈ (0, 1)` free of roots of `P`, and heights `T` (Lemma 7.1.1.1), with the hypotheses of
`tendsto_residueSum_of_clearedDecay`. -/
private theorem contour_setup (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (hedge : SLocalNonpolarEdge χ A) (f : Tests) :
    ∃ (Q : ℂ → ℂ) (σ₂ K : ℝ) (T : ℤ → ℝ), σ₂ ∈ Ioo (0 : ℝ) 1 ∧ Differentiable ℂ Q ∧
      (∀ N : ℕ, ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc (-A - 1) 2 →
        0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z →
        ‖z‖ ^ N * ‖Q z * sLocalIdelicZFunction f (chart(χ) z)‖ ≤ C) ∧
      (∀ σ ∈ ({-A, σ₂} : Set ℝ), ∀ y : ℝ, Q ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0) ∧
      (∃ c > (0 : ℝ), ∀ᶠ y : ℝ in comap abs atTop, ∀ σ ∈ ({-A, σ₂} : Set ℝ),
        c ≤ ‖Q ((σ : ℂ) + (y : ℂ) * Complex.I)‖) ∧
      0 ≤ K ∧
      (∀ k : ℤ, (0 ≤ k → T k ∈ Ioo ((k : ℝ) + K) (k + K + 1)) ∧
        (k < 0 → T k ∈ Ioo ((k : ℝ) - K - 1) (k - K))) ∧
      (∃ c > (0 : ℝ), ∀ k : ℤ, ∀ σ ∈ Icc (-A - 1) 2,
        c ≤ ‖Q ((σ : ℂ) + (T k : ℂ) * Complex.I)‖) := by
  classical
  obtain ⟨P, hP0, hProot, hPdecay⟩ := sLocalClearedDecay_singleton χ (-A - 1) 2 f
  obtain ⟨σ₂, hσ₂, hσ₂P⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset
    (P.roots.toFinset.image Complex.re)
  have hPσ₂ (y : ℝ) : P.eval ((σ₂ : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    exact hσ₂P (Finset.mem_image.mpr ⟨_, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP0).mpr h0), by simp⟩)
  have hPA (y : ℝ) : P.eval (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    exact (not_lt.mpr (hedge _ (by simp))) (hProot _ h0)
  let N : S → ℕ := fun v ↦ v.val.asIdeal.absNorm
  have hN (v : S) : 1 < N v := HeightOneSpectrum.one_lt_absNorm v.val
  let a : S → ℂ := fun v ↦ if SLocalUnramifiedAt χ v then sLocalUniformizerPhase χ v else 0
  have ha (v : S) : a v = 0 ∨ ‖a v‖ = 1 := by
    by_cases hv : SLocalUnramifiedAt χ v
    · exact Or.inr (by simp only [a, ite_eq_left hv]; exact norm_sLocalUniformizerPhase χ v)
    · exact Or.inl (ite_eq_right hv)
  have hE (z : ℂ) : sLocalFiniteEulerClearing χ z = ∏ v, (1 - a v * ((N v : ℕ) : ℂ) ^ (-z)) :=
    sLocalFiniteEulerClearing_eq_prod χ z
  obtain ⟨R₀, cP, hcP, hPlow⟩ := polynomial_exists_norm_ge _ hP0
  obtain ⟨cE, hcE, hEh⟩ := exists_eulerProduct_heights a N hN (-A - 1) 2
  obtain ⟨c₁, hc₁, hE₁⟩ := exists_eulerProduct_lowerBound a N hN ha (σ := -A) (by linarith)
  obtain ⟨c₂, hc₂, hE₂⟩ := exists_eulerProduct_lowerBound a N hN ha (σ := σ₂) hσ₂.1.ne'
  simp_rw [← hE] at hEh hE₁ hE₂
  obtain ⟨T, K, hK, hT, hQT⟩ := exists_heights_lowerBound_mul
    (Q := fun z ↦ P.eval z * sLocalFiniteEulerClearing χ z) (P := fun z ↦ P.eval z)
    (E := sLocalFiniteEulerClearing χ) (fun z ↦ rfl) hcP hPlow hcE hEh
  have hside := exists_lowerBound_mul_verticalLines (P := fun z ↦ P.eval z)
    (E := sLocalFiniteEulerClearing χ) (σ₁ := -A) (σ₂ := σ₂) hcP hPlow hc₁ hE₁ hc₂ hE₂
  refine ⟨fun z ↦ P.eval z * sLocalFiniteEulerClearing χ z, σ₂, K, T, hσ₂, ?_, ?_, ?_,
    hside, hK, hT, hQT⟩
  · have hEd : Differentiable ℂ (sLocalFiniteEulerClearing χ) := by
      rw [show sLocalFiniteEulerClearing χ = _ from funext hE]
      exact differentiable_eulerProduct a N hN
    exact P.differentiable.mul hEd
  · intro n
    obtain ⟨C, hC⟩ := hPdecay n
    exact ⟨C, fun z hz hz' ↦ hC f (Set.mem_singleton f) z hz hz'⟩
  · intro σ hσ y
    refine mul_ne_zero ?_ ?_
    · rcases hσ with rfl | rfl
      · exact hPA y
      · exact hPσ₂ y
    · rcases hσ with rfl | rfl
      · exact norm_ne_zero_iff.mp (hc₁.trans_le (hE₁ y)).ne'
      · exact norm_ne_zero_iff.mp (hc₂.trans_le (hE₂ y)).ne'

/-- Paper: Theorem 7.1.2.3, proof, pp. 321–322, and Theorem B.3.2.1, p. 606.
At a nonpolar edge, along suitable escaping heights, the joint residue sums over the strip
`-A < Re < 1` converge to θ minus the conjugate character times the normalized integral on
`Re = -A`. The heights come from the finite Euler product (Lemma 7.1.1.1). -/
theorem sLocalHomogeneousAdelicTheta_tendsto_jointResidueSum (χ : PontryaginDual Jₛ) (A : ℝ)
    (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A) (f : Tests) :
    ∃ lo hi : ℕ → ℝ, Tendsto lo atTop atBot ∧ Tendsto hi atTop atTop ∧ ∀ g : Jₛ,
      Tendsto (fun n ↦ ∑ a ∈ sLocalStripPoles χ A hA (lo n, hi n), sLocalResidueTerm χ f g a)
        atTop (𝓝 (θ(χ) f g - star (χ g : ℂ) *
          (verticalLineIntegral (fun z ↦ (((normₛ g).val : ℝ) : ℂ) ^ (-z) *
            sLocalIdelicZFunction f (chart(χ) z)) (-A) / (2 * (Real.pi : ℂ) * Complex.I)))) := by
  obtain ⟨Q, σ₂, K, T, hσ₂, hQ, hdecay, hsideQ, hsideQ', hK, hT, hQT⟩ :=
    contour_setup χ A hA hedge f
  have hZ (z : ℂ) : MeromorphicNFAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z :=
    sLocalIdelicZFunction_meromorphic f χ (mem_univ z)
  have hZR (z : ℂ) (hz : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z) :
      0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z := by
    have h := sLocalIdelicZFunction_poles f χ z
    rwa [min_eq_left hz] at h
  have hsideZ (y : ℝ) : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z))
      (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I) := hZR _ (hedge _ (by simp))
  have hright (z : ℂ) (hz : σ₂ ≤ z.re) :
      0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z :=
    (sLocalIdelicZFunction_analyticAt_of_re_pos χ f (hσ₂.1.trans_le hz)).meromorphicOrderAt_nonneg
  have hpoles (h : ℝ × ℝ) (ρ : ℂ) : ρ ∈ sLocalStripPoles χ A hA h ↔ ρ.re ∈ Ioo (-A) 1 ∧
      ρ.im ∈ Ioo h.1 h.2 ∧ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) ρ < 0 :=
    Set.Finite.mem_toFinset _
  have hshift (r : ℝ) (hr : 0 < r) := tendsto_residueSum_of_clearedDecay
    (R := fun z ↦ sLocalRhoFactor (chart(χ) z)) (σ₃ := 1) (r := r) hZ hZR hQ hdecay
    (by linarith) (by linarith [hσ₂.1]) (by linarith [hσ₂.2]) hσ₂.2.le hr hsideQ hsideQ'
    hsideZ hright hK hT hQT (sLocalStripPoles χ A hA) hpoles
  refine ⟨fun n ↦ T (-(n : ℤ)), fun n ↦ T n, ?_, ?_, fun g ↦ ?_⟩
  · have hbound (n : ℕ) : T (-(n : ℤ)) ≤ -(n : ℝ) + (K + 1) := by
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        have := ((hT 0).1 le_rfl).2
        simp only [Int.cast_zero, zero_add] at this
        simp only [Nat.cast_zero, neg_zero, zero_add]
        linarith
      · have := ((hT (-(n : ℤ))).2 (by omega)).2
        push_cast at this
        linarith
    exact tendsto_atBot_mono hbound (tendsto_atBot_add_const_right _ _
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  · refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    have := ((hT (n : ℤ)).1 (by positivity)).1
    push_cast at this
    linarith
  · have hr : (0 : ℝ) < ((normₛ g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    obtain ⟨-, hlim⟩ := hshift _ hr
    obtain ⟨hVI1, -⟩ := hshift 1 one_pos
    have hZint : Complex.VerticalIntegrable
        (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) σ₂ := by
      have := hVI1 σ₂ (by simp)
      simpa using this
    have hθ := sLocalTheta_eq_mellinInv χ f hσ₂.1 hZint g
    rw [mellinInv_eq_verticalLineIntegral] at hθ
    convert hlim.const_mul (star (χ g : ℂ)) using 1
    · funext n
      rw [Finset.mul_sum]
      rfl
    · rw [hθ]
      ring_nf

/-! ### The edge `Re z = -A` -/

/-- A nonzero polynomial with no root on a vertical line is bounded below there by a positive
constant. -/
private theorem exists_lower_bound_polynomial_vertical (P : Polynomial ℂ) (σ : ℝ)
    (hP : ∀ y : ℝ, P.eval ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    ∃ p : ℝ, 0 < p ∧ ∀ y : ℝ, p ≤ ‖P.eval ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
  let g : ℝ → ℝ := fun y ↦ ‖P.eval ((σ : ℂ) + (y : ℂ) * Complex.I)‖
  have hg : Continuous g := by
    have : Continuous fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I := by fun_prop
    exact (P.continuous.comp this).norm
  by_cases hdeg : 0 < P.degree
  · have hz : Tendsto (fun y : ℝ ↦ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖) (cocompact ℝ) atTop := by
      refine tendsto_atTop_mono (fun y ↦ ?_) tendsto_norm_cocompact_atTop
      have h := Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
      simpa using h
    obtain ⟨y₀, hy₀⟩ := hg.exists_forall_le (P.tendsto_norm_atTop hdeg hz)
    exact ⟨g y₀, norm_pos_iff.mpr (hP y₀), hy₀⟩
  · have hC := Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)
    refine ⟨g 0, norm_pos_iff.mpr (hP 0), fun y ↦ ?_⟩
    simp only [g]
    rw [hC, Polynomial.eval_C, Polynomial.eval_C]

/-- On a vertical line `Re z = -A` with `A > 0`, the finite clearing factor is bounded below by
a positive constant: each factor `1 - χ_v(π_v) q_v^{-z}` has modulus at least `q_v^A - 1`. -/
private theorem exists_lower_bound_finiteEulerClearing_edge (χ : PontryaginDual Jₛ) {A : ℝ}
    (hA : 0 < A) :
    ∃ e : ℝ, 0 < e ∧ ∀ y : ℝ,
      e ≤ ‖sLocalFiniteEulerClearing χ ((-A : ℝ) + (y : ℂ) * Complex.I)‖ := by
  classical
  have hq (v : S) : (1 : ℝ) < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  refine ⟨∏ v : S, (if SLocalUnramifiedAt χ v then
      (v.val.asIdeal.absNorm : ℝ) ^ A - 1 else 1), ?_, fun y ↦ ?_⟩
  · refine Finset.prod_pos fun v _ ↦ ?_
    split_ifs
    · exact sub_pos.mpr (Real.one_lt_rpow (hq v) hA)
    · exact one_pos
  · rw [sLocalFiniteEulerClearing_eq, norm_prod]
    refine Finset.prod_le_prod₀ (fun v _ ↦ ?_) (fun v _ ↦ ?_)
    · split_ifs
      · exact (sub_pos.mpr (Real.one_lt_rpow (hq v) hA)).le
      · exact zero_le_one
    · split_ifs with hv
      · have hn : ‖sLocalUniformizerPhase χ v *
            ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-((-A : ℝ) + (y : ℂ) * Complex.I))‖ =
            (v.val.asIdeal.absNorm : ℝ) ^ A := by
          rw [norm_mul, norm_sLocalUniformizerPhase, one_mul,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (by
              have := hq v; intro h; rw [h] at this; norm_num at this))]
          simp
        have h := norm_sub_norm_le (sLocalUniformizerPhase χ v *
          ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-((-A : ℝ) + (y : ℂ) * Complex.I))) 1
        rw [hn, norm_one, norm_sub_rev] at h
        exact h
      · simp

/-- Paper: Theorem 7.1.2.3, proof, p. 322. At a nonpolar edge, uniform cleared decay of a set of
tests bounds their Z-functions on the line `Re z = -A` by `K (1 + y²)⁻¹`, uniformly. -/
private theorem exists_edge_bound (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (hedge : SLocalNonpolarEdge χ A) (B : Set Tests) (hB : SLocalClearedDecay χ (-A - 1) 2 B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f ∈ B, ∀ y : ℝ,
      ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖ ≤
        K * (1 + y ^ 2)⁻¹ := by
  obtain ⟨P, -, hProot, hdec⟩ := hB
  obtain ⟨C, hC⟩ := hdec 2
  have hPne : ∀ y : ℝ, P.eval (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro y h0
    have h1 := hProot _ h0
    have h2 := hedge (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I) (by simp)
    exact absurd h1 (not_lt.mpr h2)
  obtain ⟨p, hp, hpP⟩ := exists_lower_bound_polynomial_vertical P (-A) hPne
  obtain ⟨e, he, heE⟩ := exists_lower_bound_finiteEulerClearing_edge χ hA
  set m : ℝ := min (A ^ 2) 1 with hm
  have hm0 : 0 < m := lt_min (by positivity) one_pos
  refine ⟨max C 0 / (m * p * e), by positivity, fun f hf y ↦ ?_⟩
  set z : ℂ := ((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I with hz
  have hre : z.re ∈ Icc (-A - 1) 2 := by
    simp only [hz, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    constructor <;> linarith
  have hord : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z := by
    have h := sLocalIdelicZFunction_poles f χ z
    have h2 := hedge z (by simp [hz])
    rw [min_eq_left h2] at h
    exact h
  have hbd := hC f hf z hre hord
  have hz2 : m * (1 + y ^ 2) ≤ ‖z‖ ^ 2 := by
    have hn : ‖z‖ ^ 2 = A ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hz]
      ring
    rw [hn]
    have h1 : m ≤ A ^ 2 := min_le_left _ _
    have h2 : m ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg y]
  set Zv := ‖sLocalIdelicZFunction f (chart(χ) z)‖
  have hprod : ‖z‖ ^ 2 * ‖P.eval z * sLocalFiniteEulerClearing χ z *
      sLocalIdelicZFunction f (chart(χ) z)‖ =
      ‖z‖ ^ 2 * ‖P.eval z‖ * ‖sLocalFiniteEulerClearing χ z‖ * Zv := by
    rw [norm_mul, norm_mul]; ring
  have hlow : m * (1 + y ^ 2) * p * e * Zv ≤ max C 0 := by
    calc m * (1 + y ^ 2) * p * e * Zv
        ≤ ‖z‖ ^ 2 * ‖P.eval z‖ * ‖sLocalFiniteEulerClearing χ z‖ * Zv := by
          gcongr
          · exact hpP y
          · exact heE y
      _ ≤ max C 0 := by rw [← hprod]; exact hbd.trans (le_max_left _ _)
  have hpos : 0 < m * (1 + y ^ 2) * p * e := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : Zv * (m * p * e * (1 + y ^ 2)) = m * (1 + y ^ 2) * p * e * Zv := by ring
  calc Zv * (m * p * e) = Zv * (m * p * e * (1 + y ^ 2)) * (1 + y ^ 2)⁻¹ := by
        field_simp
    _ ≤ max C 0 * (1 + y ^ 2)⁻¹ := by
        rw [this]; gcongr

/-- At a nonpolar edge, the Z-function of one test is continuous on the line `Re z = -A`. -/
private theorem continuous_zFunction_edge (χ : PontryaginDual Jₛ) (A : ℝ)
    (hedge : SLocalNonpolarEdge χ A) (f : Tests) :
    Continuous fun y : ℝ ↦
      sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I)) := by
  have hl : Continuous fun y : ℝ ↦ ((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I := by fun_prop
  have hZ : ∀ z : ℂ, z.re = -A →
      ContinuousAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z := by
    intro z hz
    have hord : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z := by
      have h := sLocalIdelicZFunction_poles f χ z
      rw [min_eq_left (hedge z hz)] at h
      exact h
    exact (((sLocalIdelicZFunction_meromorphic f χ) (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      hord).continuousAt
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  exact ContinuousAt.comp (g := fun z ↦ sLocalIdelicZFunction f (chart(χ) z))
    (hZ _ (by simp)) hl.continuousAt

/-- At a nonpolar edge, an edge bound `K (1 + y²)⁻¹` makes `Z(f, ·)` integrable on `Re z = -A`,
with integral of the norm at most `K π`. -/
private theorem verticalIntegrable_of_edge_bound (χ : PontryaginDual Jₛ) (A : ℝ)
    (hedge : SLocalNonpolarEdge χ A) (f : Tests) {K : ℝ}
    (hK : ∀ y : ℝ, ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖ ≤
      K * (1 + y ^ 2)⁻¹) :
    Complex.VerticalIntegrable (Z(χ, f)) (-A) ∧
      (∫ y : ℝ, ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖) ≤
        K * Real.pi := by
  have hint : Integrable fun y : ℝ ↦
      sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I)) :=
    (integrable_inv_one_add_sq.const_mul K).mono'
      (continuous_zFunction_edge χ A hedge f).aestronglyMeasurable (Eventually.of_forall hK)
  refine ⟨hint, ?_⟩
  calc (∫ y : ℝ, ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖)
      ≤ ∫ y : ℝ, K * (1 + y ^ 2)⁻¹ :=
        integral_mono hint.norm (integrable_inv_one_add_sq.const_mul K) hK
    _ = K * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- Paper: Theorem 7.1.2.3, proof, p. 322. On `Re z = -A` one has `|r^{-z}| = r^A`, so the
normalized line integral of `r^{-z} Z(f, z)` has norm at most `r^A / (2π)` times the integral of
`‖Z(f, ·)‖`. -/
private theorem norm_verticalLineIntegral_edge_le (χ : PontryaginDual Jₛ) (A : ℝ) (f : Tests)
    (g : Jₛ) :
    ‖star (χ g : ℂ) * (verticalLineIntegral (fun z ↦ (((normₛ g).val : ℝ) : ℂ) ^ (-z) *
        sLocalIdelicZFunction f (chart(χ) z)) (-A) / (2 * (Real.pi : ℂ) * Complex.I))‖ ≤
      ((∫ y : ℝ, ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖) /
        (2 * Real.pi)) * ((normₛ g).val : ℝ) ^ A := by
  set r : ℝ := ((normₛ g).val : ℝ)
  have hr : 0 < r := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hpt (y : ℝ) : ‖(r : ℂ) ^ (-(((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
      sLocalIdelicZFunction f (chart(χ) (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ =
      r ^ A * ‖sLocalIdelicZFunction f (chart(χ) (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr]
    simp
  have h2pi : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [norm_mul, norm_star, Circle.norm_coe, one_mul, norm_div, h2pi, verticalLineIntegral,
    norm_mul, Complex.norm_I, one_mul]
  calc ‖∫ y : ℝ, (r : ℂ) ^ (-(((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        sLocalIdelicZFunction f (chart(χ) (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ /
        (2 * Real.pi)
      ≤ (∫ y : ℝ, r ^ A *
          ‖sLocalIdelicZFunction f (chart(χ) (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖) /
          (2 * Real.pi) := by
        gcongr
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        exact integral_congr_ae (Eventually.of_forall hpt)
    _ = _ := by rw [integral_const_mul]; ring

/-- Paper: Theorem 7.1.2.3, proof, p. 322. At a nonpolar edge `Re z = -A`, the Z-function of every
test is integrable on the edge, and the conjugate character times the normalized edge integral of
`|g|^{-z} Z(f, z)` is at most `(∫ ‖Z(f, -A + iy)‖ dy / 2π) |g|^A`, and at most `C |g|^A`
uniformly on every bounded set of tests. These are the two remainder bounds of Theorem 7.1.2.3. -/
theorem sLocalIdelicZFunction_edgeIntegral_bounds (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (hedge : SLocalNonpolarEdge χ A) :
    (∀ f : Tests, Complex.VerticalIntegrable (Z(χ, f)) (-A) ∧ ∀ g : Jₛ,
      ‖star (χ g : ℂ) * (verticalLineIntegral (fun z ↦ (((normₛ g).val : ℝ) : ℂ) ^ (-z) *
          sLocalIdelicZFunction f (chart(χ) z)) (-A) / (2 * (Real.pi : ℂ) * Complex.I))‖ ≤
        ((∫ y : ℝ, ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖) /
          (2 * Real.pi)) * ((normₛ g).val : ℝ) ^ A) ∧
    (∀ B : Set Tests, Bornology.IsVonNBounded ℂ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ B, ∀ g : Jₛ,
      ‖star (χ g : ℂ) * (verticalLineIntegral (fun z ↦ (((normₛ g).val : ℝ) : ℂ) ^ (-z) *
          sLocalIdelicZFunction f (chart(χ) z)) (-A) / (2 * (Real.pi : ℂ) * Complex.I))‖ ≤
        C * ((normₛ g).val : ℝ) ^ A) := by
  refine ⟨fun f ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨K, -, hKb⟩ := exists_edge_bound χ A hA hedge {f}
      (sLocalClearedDecay_singleton χ (-A - 1) 2 f)
    exact ⟨(verticalIntegrable_of_edge_bound χ A hedge f (hKb f rfl)).1,
      fun g ↦ norm_verticalLineIntegral_edge_le χ A f g⟩
  · obtain ⟨K, hK0, hKb⟩ := exists_edge_bound χ A hA hedge B
      (sLocalClearedDecay_of_isVonNBounded χ (-A - 1) 2 B hB)
    refine ⟨K * Real.pi / (2 * Real.pi), by positivity, fun f hf g ↦
      (norm_verticalLineIntegral_edge_le χ A f g).trans ?_⟩
    gcongr
    exact (verticalIntegrable_of_edge_bound χ A hedge f (hKb f hf)).2

/-- Paper: p. 389, (8.4.0.4)–(8.4.0.5), with Theorem 7.1.2.3, pp. 318, 322. A test whose
Z-function has finitely many poles in the strip `-A < Re z < 1` has the finite expansion: θ is the
sum of the residue terms at those poles, up to the remainder bound of Theorem 7.1.2.3. No
summation question arises, so no separation is needed.
Deviation: The paper states one-term expansions for tests supported where `x_v = 0` and `x_w ≠ 0`
for `w ≠ v`; here only finitely many poles in the strip are assumed. The terms are the residues of
`|g|^{-z} Z(f, z)` times the conjugate character (F87, F89), the left edge is nonpolar (F90), and
the bound holds for every `g`, not only as `|g| → 0`. -/
theorem sLocalHomogeneousAdelicTheta_expansion_of_finite_poles (χ : PontryaginDual Jₛ) (A : ℝ)
    (hA : 0 < A) (_hedge : SLocalNonpolarEdge χ A) (f : Tests)
    (hfin : {z : ℂ | z.re ∈ Ioo (-A) 1 ∧
      meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z < 0}.Finite) :
    let Z (z : ℂ) := sLocalIdelicZFunction f (chart(χ) z)
    let r (g : Jₛ) : ℝ := (normₛ g).val
    let ω := χ.comp (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ : (normₛ).ker →ₜ* Jₛ)
    let θ := sLocalHomogeneousAdelicTheta F S (sLocalNormOneQuotientMeasure F S) ω
    Complex.VerticalIntegrable Z (-A) ∧ ∀ g : Jₛ,
      ‖θ f g - ∑ a ∈ hfin.toFinset, sLocalResidueTerm χ f g a‖ ≤
        ((∫ y : ℝ, ‖Z ((-A : ℝ) + (y : ℂ) * Complex.I)‖) / (2 * Real.pi)) * r g ^ A := by
  dsimp only
  obtain ⟨hE, -⟩ := sLocalIdelicZFunction_edgeIntegral_bounds χ A hA _hedge
  refine ⟨(hE f).1, fun g ↦ ?_⟩
  obtain ⟨lo, hi, hlo, hhi, hjoint⟩ :=
    sLocalHomogeneousAdelicTheta_tendsto_jointResidueSum χ A hA _hedge f
  have hpoles (h : ℝ × ℝ) (ρ : ℂ) : ρ ∈ sLocalStripPoles χ A hA h ↔ ρ.re ∈ Ioo (-A) 1 ∧
      ρ.im ∈ Ioo h.1 h.2 ∧ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) ρ < 0 :=
    Set.Finite.mem_toFinset _
  -- the poles of `Z(f, ·)` in the strip lie below a common height `H`
  set H : ℝ := ∑ a ∈ hfin.toFinset, |a.im| + 1
  have hH (a : ℂ) (ha : a ∈ hfin.toFinset) : |a.im| < H :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun a : ℂ ↦ |a.im|) (fun _ _ ↦ abs_nonneg _) ha)
      (lt_add_one _)
  have hr : (0 : ℝ) < ((normₛ g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hev : ∀ᶠ n in atTop,
      ∑ a ∈ hfin.toFinset, sLocalResidueTerm χ f g a =
        ∑ a ∈ sLocalStripPoles χ A hA (lo n, hi n), sLocalResidueTerm χ f g a := by
    filter_upwards [hlo.eventually (eventually_lt_atBot (-H)),
      hhi.eventually (eventually_gt_atTop H)] with n hn₁ hn₂
    refine Finset.sum_subset (fun a ha ↦ ?_) (fun a ha hna ↦ ?_)
    · obtain ⟨hre, hpole⟩ := hfin.mem_toFinset.mp ha
      have hρ : meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0 := by
        by_contra hρ
        have h := sLocalIdelicZFunction_poles f χ a
        rw [min_eq_left (not_lt.mp hρ)] at h
        exact absurd hpole (not_lt.mpr h)
      have him := abs_lt.mp (hH a ha)
      exact (hpoles _ a).mpr ⟨hre, ⟨by linarith [him.1], by linarith [him.2]⟩, hρ⟩
    · have hre := ((hpoles _ a).mp ha).1
      have hreg : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) a :=
        not_lt.mp fun h ↦ hna (hfin.mem_toFinset.mpr ⟨hre, h⟩)
      have hZa : AnalyticAt ℂ (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) a :=
        (sLocalIdelicZFunction_meromorphic f χ (mem_univ a)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
          hreg
      have hra : AnalyticAt ℂ (fun z : ℂ ↦ ((((normₛ g).val : ℝ)) : ℂ) ^ (-z)) a :=
        ((differentiable_id.neg).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))).analyticAt a
      have hprod := hra.fun_mul hZa
      change star (χ g : ℂ) * complexResidue _ a = 0
      rw [contour_complexResidue_eq_zero hprod.meromorphicAt hprod.meromorphicOrderAt_nonneg,
        mul_zero]
  have hlim := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) (hjoint g)
  rw [hlim, sub_sub_cancel]
  exact (hE f).2 g

end Sep

end RiemannMasullo.Isolated
