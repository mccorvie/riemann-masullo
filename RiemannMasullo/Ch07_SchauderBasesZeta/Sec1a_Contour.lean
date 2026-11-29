module

public import RiemannMasullo.Ch07_SchauderBasesZeta.Sec1a_Separation
import Mathlib.Analysis.MellinInversion
import RiemannMasullo.Ch05_ThetaZSpaces.Sec3b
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

end Sep

end RiemannMasullo.Isolated
