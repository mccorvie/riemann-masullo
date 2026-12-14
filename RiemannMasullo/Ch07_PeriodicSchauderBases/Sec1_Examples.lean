module

public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec1

/-! # A Fourier series on the unit circle -/

@[expose] public noncomputable section

open Filter Set Topology

namespace RiemannMasullo.HalfRadiusFourier

/-- Paper: Example 7.1.1.2, p. 308. The example's function is the rational expression in the cosine.
Deviation: As in §7.1, the Lean uses the one-periodic lift to the real line. -/
def φ (x : ℝ) : ℂ := 3 / (5 - 4 * (Real.cos (2 * Real.pi * x) : ℂ))

/-- Paper: Example 7.1.1.2, p. 308. The geometric-series variable runs around the
circle of radius one half. -/
def z (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x) / 2

private theorem z_phase (x : ℝ) :
    (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

private theorem norm_z (x : ℝ) : ‖z x‖ = 1 / 2 := by
  rw [z, norm_div, z_phase, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- Paper: Example 7.1.1.2, p. 308. Adding the two geometric series gives the
quotient of the two real expressions in the radius and the distance to one. -/
theorem geometric_series (x : ℝ) :
    1 + ∑' j : ℕ, (z x ^ (j + 1) + star (z x) ^ (j + 1)) =
      (((1 - ‖z x‖ ^ 2) / ‖1 - z x‖ ^ 2 : ℝ) : ℂ) := by
  have hz : ‖z x‖ < 1 := by rw [norm_z]; norm_num
  have hs : ‖star (z x)‖ < 1 := by rwa [norm_star]
  have h₁ := IsUnit.one_sub_of_norm_lt_one hz |>.ne_zero
  have h₂ := IsUnit.one_sub_of_norm_lt_one hs |>.ne_zero
  have hzp : Summable (fun j : ℕ ↦ z x ^ (j + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_norm_lt_one hz)
  have hsp : Summable (fun j : ℕ ↦ star (z x) ^ (j + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_norm_lt_one hs)
  rw [hzp.tsum_add hsp,
    geom_series_succ _ hz, geom_series_succ _ hs,
    tsum_geometric_of_norm_lt_one hz, tsum_geometric_of_norm_lt_one hs,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_pow,
    ← Complex.mul_conj' (z x), ← Complex.mul_conj' (1 - z x)]
  change 1 + ((1 - z x)⁻¹ - 1 + ((1 - star (z x))⁻¹ - 1)) =
    (1 - z x * star (z x)) / ((1 - z x) * star (1 - z x))
  rw [star_sub, star_one]
  field_simp [h₁, h₂]
  ring

/-- Paper: Example 7.1.1.2, p. 308. The geometric quotient is the specified
cosine function. -/
theorem geometric_quotient (x : ℝ) :
    (((1 - ‖z x‖ ^ 2) / ‖1 - z x‖ ^ 2 : ℝ) : ℂ) = φ x := by
  have htrace : z x + star (z x) = (Real.cos (2 * Real.pi * x) : ℂ) := by
    have hre (w : ℂ) : (w / 2).re = w.re / 2 := Complex.div_ofReal_re w 2
    change z x + (starRingEnd ℂ) (z x) = _
    rw [Complex.add_conj, Complex.ofReal_inj, z, hre, z_phase, Complex.exp_ofReal_mul_I_re]
    ring
  have hden : (‖1 - z x‖ : ℂ) ^ 2 =
      (5 - 4 * (Real.cos (2 * Real.pi * x) : ℂ)) / 4 := by
    rw [← Complex.mul_conj']
    change (1 - z x) * star (1 - z x) = _
    rw [star_sub, star_one, show (1 - z x) * (1 - star (z x)) =
      1 - (z x + star (z x)) + z x * star (z x) by ring, htrace]
    change 1 - _ + z x * (starRingEnd ℂ) (z x) = _
    rw [Complex.mul_conj', norm_z]
    push_cast
    ring
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_pow, hden, norm_z, Complex.ofReal_div, φ]
  norm_num
  rw [div_div_eq_mul_div]
  ring

/-- Paper: Example 7.1.1.2, p. 308. The paired geometric partial sums converge
uniformly to the periodic lift. -/
theorem geometric_uniform :
    TendstoUniformly (fun n x ↦ 1 + ∑ j ∈ Finset.range n,
      (z x ^ (j + 1) + star (z x) ^ (j + 1))) φ atTop := by
  have h := tendstoUniformly_tsum_nat
    (f := fun j x ↦ z x ^ (j + 1) + star (z x) ^ (j + 1))
    (u := fun j ↦ (1 / 2 : ℝ) ^ j)
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))
    (fun j x ↦ calc
      _ ≤ ‖z x ^ (j + 1)‖ + ‖star (z x) ^ (j + 1)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) ^ j := by rw [norm_pow, norm_pow, norm_star, norm_z, pow_succ]; ring)
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x
  rw [← geometric_quotient x, ← geometric_series x, dist_eq_norm, add_sub_add_left_eq_sub]
  simpa only [dist_eq_norm] using hn x

local notation "mode" => (fun (m : ℤ) (x : ℝ) ↦
  (2 : ℂ) ^ (-|m|) * fourier m (x : AddCircle (1 : ℝ)))

private theorem periodic_φ : Function.Periodic φ 1 := by
  intro x
  rw [φ, φ, mul_add, mul_one, Real.cos_add_two_pi]

private theorem mode_natCast (n : ℕ) (x : ℝ) : mode (n : ℤ) x = z x ^ n := by
  change (2 : ℂ) ^ (-|(n : ℤ)|) * fourier (n : ℤ) (x : AddCircle (1 : ℝ)) = _
  rw [abs_of_nonneg (Int.natCast_nonneg n), zpow_neg, zpow_natCast, fourier_coe_apply,
    Complex.ofReal_one, div_one, z, div_pow, mul_comm, ← div_eq_mul_inv, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem mode_neg_natCast (n : ℕ) (x : ℝ) : mode (-(n : ℤ)) x = star (z x) ^ n := by
  have h := congrArg (starRingEnd ℂ) (mode_natCast n x)
  simpa only [map_mul, map_zpow₀, map_ofNat, map_pow, starRingEnd_apply, abs_neg,
    fourier_neg] using h

private theorem hasSum_mode (x : ℝ) : HasSum (fun m ↦ mode m x) (φ x) := by
  have hz : ‖z x‖ < 1 := by rw [norm_z]; norm_num
  have hs : ‖star (z x)‖ < 1 := by rwa [norm_star]
  have hp : Summable (fun j : ℕ ↦ z x ^ (j + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_norm_lt_one hz)
  have hn : Summable (fun j : ℕ ↦ star (z x) ^ (j + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_norm_lt_one hs)
  have hp' : HasSum (fun j : ℕ ↦ mode ((j + 1 : ℕ) : ℤ) x) (∑' j : ℕ, z x ^ (j + 1)) :=
    hp.hasSum.congr_fun fun j ↦ mode_natCast (j + 1) x
  have hn' : HasSum (fun j : ℕ ↦ mode (-((j + 1 : ℕ) : ℤ)) x)
      (∑' j : ℕ, star (z x) ^ (j + 1)) :=
    hn.hasSum.congr_fun fun j ↦ mode_neg_natCast (j + 1) x
  have h0 : mode (0 : ℤ) x = 1 := by simp
  rw [← geometric_quotient x, ← geometric_series x, hp.tsum_add hn, ← add_assoc, ← h0]
  exact hp'.zero_add.of_nat_of_neg_add_one
    (by simpa only [Nat.cast_add, Nat.cast_one] using hn')

/-- Paper: Example 7.1.1.2, p. 308. The coefficient at integer frequency m,
for Haar measure of mass one, is two to the power minus the absolute value of m. -/
theorem coefficient (m : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) φ m = (2 : ℂ) ^ (-|m|) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h : fourierCoeff (periodic_φ.lift : AddCircle (1 : ℝ) → ℂ) =
      fun n : ℤ ↦ (2 : ℂ) ^ (-|n|) := by
    apply fourierCoeff_eq_of_hasSum
    intro t
    obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ico t
    simpa only [Function.Periodic.lift_coe, smul_eq_mul, mul_comm] using hasSum_mode x
  have hm := congrFun h m
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add] at hm
  rw [fourierCoeffOn_eq_integral, sub_zero]
  simpa only [Function.Periodic.lift_coe] using hm

local notation "term" => (fun (N m : ℕ) ↦ (m : ℝ) ^ N / 2 ^ m)
local notation "bound" => (fun (N M : ℕ) ↦
  2 * (2 * Real.pi) ^ N * ∑' j : ℕ, term N (M + 1 + j))

local notation "majorant" => (fun (N : ℕ) (m : ℤ) ↦ (2 * Real.pi) ^ N * term N (Int.natAbs m))

private theorem contDiff_mode (m : ℤ) : ContDiff ℝ ⊤ (mode m) := by
  have hcoe : ContDiff ℝ ⊤ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have harg : ContDiff ℝ ⊤ (fun x : ℝ ↦ (2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ)) :=
    contDiff_const.mul hcoe
  simpa only [fourier_coe_apply, Complex.ofReal_one, div_one] using
    (contDiff_const (c := (2 : ℂ) ^ (-|m|))).mul harg.cexp

open scoped ContDiff in
private theorem contDiff_φ : ContDiff ℝ ∞ φ := by
  have hphase : ContDiff ℝ ∞
      (fun x : ℝ ↦ ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
  have hcos : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re] using
      Complex.reCLM.contDiff.comp hphase.cexp
  have hden (x : ℝ) : 0 < 5 - 4 * Real.cos (2 * Real.pi * x) := by
    linarith [Real.cos_le_one (2 * Real.pi * x)]
  have h : ContDiff ℝ ∞ (fun x ↦ 3 / (5 - 4 * Real.cos (2 * Real.pi * x))) :=
    contDiff_const.div (contDiff_const.sub (contDiff_const.mul hcos)) fun x ↦ (hden x).ne'
  convert Complex.ofRealCLM.contDiff.comp h using 1
  funext x
  simp only [φ, Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]

private theorem iteratedDeriv_mode (N : ℕ) (m : ℤ) :
    iteratedDeriv N (mode m) = fun x ↦ (2 * Real.pi * Complex.I * (m : ℂ)) ^ N * mode m x := by
  induction N with
  | zero => simp
  | succ N ih =>
    funext x
    rw [iteratedDeriv_succ, ih]
    apply HasDerivAt.deriv
    simpa only [Complex.ofReal_one, div_one, pow_succ, mul_left_comm, mul_assoc] using
      (((hasDerivAt_fourier 1 m x).const_mul ((2 : ℂ) ^ (-|m|))).const_mul
        ((2 * Real.pi * Complex.I * (m : ℂ)) ^ N))

private theorem norm_iteratedDeriv_mode (N : ℕ) (m : ℤ) (x : ℝ) :
    ‖iteratedDeriv N (mode m) x‖ = majorant N m := by
  have hm : |(m : ℝ)| = (m.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [iteratedDeriv_mode]
  simp only [norm_mul, norm_pow, norm_zpow, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_intCast, hm, fourier_apply, Circle.norm_coe]
  rw [← Int.natCast_natAbs, zpow_neg, zpow_natCast, mul_pow, div_eq_mul_inv]
  ring

private theorem summable_majorant (N : ℕ) : Summable (majorant N) := by
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (r := (2 : ℝ)⁻¹) N (by norm_num)
  have h : Summable (term N) := by
    simpa only [div_eq_mul_inv, inv_pow] using hgeom
  have hn : Summable (fun j : ℕ ↦ term N (j + 1)) := (summable_nat_add_iff 1).2 h
  have hneg : Summable (fun j : ℕ ↦ term N (-(j + 1 : ℤ)).natAbs) := by
    refine hn.congr fun j ↦ ?_
    rw [← Nat.cast_succ, Int.natAbs_neg, Int.natAbs_natCast]
  have hi : Summable (fun m : ℤ ↦ term N m.natAbs) :=
    Summable.of_nat_of_neg_add_one (by simpa only [Int.natAbs_natCast] using h) hneg
  exact hi.mul_left ((2 * Real.pi) ^ N)

private theorem iteratedDeriv_sum_mode (N : ℕ) (s : Finset ℤ) (x : ℝ) :
    iteratedDeriv N (fun t ↦ ∑ m ∈ s, mode m t) x = ∑ m ∈ s, iteratedDeriv N (mode m) x :=
  iteratedDeriv_fun_sum fun m _ ↦ ((contDiff_mode m).of_le le_top).contDiffAt

private theorem hasSum_iteratedDeriv_mode (N : ℕ) (x : ℝ) :
    HasSum (fun m ↦ iteratedDeriv N (mode m) x) (iteratedDeriv N φ x) := by
  obtain ⟨y, hy, he⟩ := AddCircle.eq_coe_Ico (x : AddCircle (1 : ℝ))
  have hper : Function.Periodic (iteratedDeriv N φ) 1 := by
    intro t
    rw [← congrFun (iteratedDeriv_comp_add_const N φ 1) t, funext periodic_φ]
  have hxy : iteratedDeriv N φ y = iteratedDeriv N φ x := by
    rw [← hper.lift_coe y, ← hper.lift_coe x, he]
  have hsum : HasSum (fun m ↦ iteratedDeriv N (mode m) y) (iteratedDeriv N φ y) := by
    simpa only [HasSum, SummationFilter.unconditional_filter, coefficient, iteratedDeriv_sum_mode]
      using (smooth_fourier_series contDiff_φ periodic_φ N).tendsto_at hy
  rw [← hxy]
  refine hsum.congr_fun fun m ↦ ?_
  simp only [iteratedDeriv_mode, he]

private theorem tsum_majorant_outside (N M : ℕ) :
    (∑' m : {m : ℤ // m ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)}, majorant N m.val) =
      bound N M := by
  let f : ℕ ⊕ ℕ → {m : ℤ // m ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)} :=
    Sum.elim (fun j ↦ ⟨(M + 1 + j : ℕ), by rw [Finset.mem_Icc]; omega⟩)
      (fun j ↦ ⟨-((M + 1 + j : ℕ) : ℤ), by rw [Finset.mem_Icc]; omega⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have he := congrArg Subtype.val hij
      cases i <;> cases j <;> simp only [f, Sum.elim_inl, Sum.elim_inr,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he ⊢ <;> omega
    · intro m
      have hm := m.property
      rw [Finset.mem_Icc] at hm
      by_cases hp : (M : ℤ) < m.val
      · refine ⟨Sum.inl (m.val - M - 1).toNat, Subtype.ext ?_⟩
        change (↑(M + 1 + (m.val - M - 1).toNat) : ℤ) = m.val
        omega
      · refine ⟨Sum.inr (-m.val - M - 1).toNat, Subtype.ext ?_⟩
        change -(↑(M + 1 + (-m.val - M - 1).toNat) : ℤ) = m.val
        omega
  have h := (summable_majorant N).subtype
    (fun m ↦ m ∉ Finset.Icc (-(M : ℤ)) (M : ℤ))
  rw [← (Equiv.ofBijective f hf).tsum_eq]
  change (∑' i : ℕ ⊕ ℕ, majorant N (f i).val) = _
  have h' : Summable (fun i : ℕ ⊕ ℕ ↦ majorant N (f i).val) :=
    (Equiv.ofBijective f hf).summable_iff.mpr h
  rw [Summable.tsum_sum (h'.comp_injective Sum.inl_injective)
    (h'.comp_injective Sum.inr_injective)]
  simp only [f, Sum.elim_inl, Sum.elim_inr, Int.natAbs_natCast, Int.natAbs_neg, tsum_mul_left]
  ring

/-- Paper: Example 7.1.1.2, p. 308. The supremum of the Nth derivative of the
symmetric Fourier remainder on the fundamental interval satisfies the printed tail bound. -/
theorem derivative_tail_bound (N M : ℕ) (hN : 1 ≤ N) :
    let tail := fun x ↦ φ x - ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), mode m x
    (⨆ x : Ico (0 : ℝ) 1, ‖iteratedDeriv N tail x‖) ≤ bound N M := by
  let s := Finset.Icc (-(M : ℤ)) (M : ℤ)
  change (⨆ x : Ico (0 : ℝ) 1,
    ‖iteratedDeriv N (fun t ↦ φ t - ∑ m ∈ s, mode m t) x‖) ≤ bound N M
  let : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_lt_one⟩⟩
  apply ciSup_le
  intro x
  have hφ' : ContDiff ℝ N φ := contDiff_φ.of_le (by simp)
  have hφ := hφ'.contDiffAt (x := (x : ℝ))
  have hsum : ContDiffAt ℝ N (fun t ↦ ∑ m ∈ s, mode m t) (x : ℝ) := by
    exact ContDiffAt.sum fun m _ ↦ ((contDiff_mode m).of_le le_top).contDiffAt
  rw [iteratedDeriv_fun_sub hφ hsum, iteratedDeriv_sum_mode]
  have h := hasSum_iteratedDeriv_mode N (x : ℝ)
  have hcompl := h.summable.sum_add_tsum_subtype_compl s
  rw [h.tsum_eq, ← eq_sub_iff_add_eq'] at hcompl
  rw [← hcompl, ← tsum_majorant_outside]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · exact ((summable_majorant N).subtype _).congr fun m ↦
      (norm_iteratedDeriv_mode N m.val x).symm
  · exact tsum_congr fun m ↦ norm_iteratedDeriv_mode N m.val x

/-- Paper: Example 7.1.1.2, p. 308. The ratio of consecutive terms of the
positive majorant tends to one half. -/
theorem ratio_limit (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun m ↦ term N (m + 1) / term N m) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun m : ℕ ↦ (1 + 1 / (m : ℝ)) ^ N / 2) atTop (𝓝 (1 / 2)) := by
    simpa only [add_zero, one_pow] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat).pow N |>.div_const 2
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hbase : 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / m := by field_simp
  simp only [hbase, div_pow, Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ)]
  field_simp

/-- Paper: Example 7.1.1.2, p. 308. The bound tends to zero with the cutoff,
including the geometric tail for derivative order zero. -/
theorem tail_bound_limit (N : ℕ) :
    Tendsto (bound N) atTop (𝓝 0) := by
  have h := (tendsto_sum_nat_add (term N)).comp (tendsto_add_atTop_nat 1)
  have h' := h.const_mul (2 * (2 * Real.pi) ^ N)
  rw [mul_zero] at h'
  refine h'.congr fun M ↦ congrArg (fun a : ℝ ↦ 2 * (2 * Real.pi) ^ N * a) ?_
  exact tsum_congr fun j ↦ congrArg (term N) (Nat.add_comm j (M + 1))

/-- Paper: Example 7.1.1.2, p. 308. Under every enumeration the Fourier series
and all its differentiated series converge uniformly to the corresponding derivative. -/
theorem uniform_in_every_order (σ : ℕ ≃ ℤ) (k : ℕ) :
    TendstoUniformly (fun n x ↦ ∑ j ∈ Finset.range n, iteratedDeriv k (mode (σ j)) x)
      (iteratedDeriv k φ) atTop := by
  have hsum (x : ℝ) :
      HasSum (fun j ↦ iteratedDeriv k (mode (σ j)) x) (iteratedDeriv k φ x) :=
    σ.hasSum_iff.mpr (hasSum_iteratedDeriv_mode k x)
  have hu := tendstoUniformly_tsum_nat
    (f := fun j x ↦ iteratedDeriv k (mode (σ j)) x)
    (σ.summable_iff.mpr (summable_majorant k))
    (fun j x ↦ (norm_iteratedDeriv_mode k (σ j) x).le)
  simpa only [fun x ↦ (hsum x).tsum_eq] using hu

end RiemannMasullo.HalfRadiusFourier
