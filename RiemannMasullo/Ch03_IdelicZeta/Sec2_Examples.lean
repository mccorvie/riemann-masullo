module

public import RiemannMasullo.Ch03_IdelicZeta.Sec2

/-! # The value of the rational eta example at the norm character -/

@[expose] public noncomputable section

namespace RiemannMasullo

open Filter NumberField
open scoped Topology

/-- Paper: Example 3.2.2.4, p. 99. The continued global idelic Z-function of the
rational eta test has value −log 2 at the norm character. -/
theorem ratEtaTest_zFunction_one :
    globalIdelicZFunction ratEtaTest
      (ideleClassNormTwist (1 : PontryaginDual (IdeleClassGroup (𝓞 ℚ) ℚ)) 1) =
        -(Real.log 2 : ℂ) := by
  let U : Set ℂ := {s | 1 < s.re}
  -- The real axis approaches 1 from within the half-plane of convergence.
  have hpath : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[U] (1 : ℂ)) := by
    have h := Complex.continuous_ofReal.continuousWithinAt (s := Set.Ioi (1 : ℝ)) (x := 1)
    simpa only [Complex.ofReal_one] using
      h.tendsto_nhdsWithin (t := U) (fun x hx ↦ by simpa [U] using hx)
  let : NeBot (𝓝[U] (1 : ℂ)) := hpath.neBot
  have hpunctured : 𝓝[U] (1 : ℂ) ≤ 𝓝[≠] (1 : ℂ) := nhdsWithin_mono _ fun s hs ↦ by
    have hre : 1 < s.re := hs
    exact Set.mem_compl_singleton_iff.mpr fun h ↦ by simp [h] at hre

  have hderiv : HasDerivAt (fun s : ℂ ↦ 1 - (2 : ℂ) ^ (s - 1)) (-(Real.log 2 : ℂ)) 1 := by
    have hlog : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
      simpa only [Complex.ofReal_ofNat] using (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
    have hd := ((hasDerivAt_id (1 : ℂ)).sub_const 1).const_cpow
      (c := (2 : ℂ)) (Or.inl (by norm_num))
    simpa only [id_eq, sub_self, Complex.cpow_zero, one_mul, mul_one, hlog] using hd.const_sub 1
  have hfactor : Tendsto (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (s - 1)) / (s - 1))
      (𝓝[U] (1 : ℂ)) (𝓝 (-(Real.log 2 : ℂ))) := by
    refine (hderiv.tendsto_slope.mono_left hpunctured).congr fun s ↦ ?_
    simp only [slope_def_field, sub_self, Complex.cpow_zero, sub_zero]
  have hGamma : Tendsto Complex.Gammaℝ (𝓝[U] (1 : ℂ)) (𝓝 1) := by
    have hinv : Tendsto (fun s ↦ (Complex.Gammaℝ s)⁻¹) (𝓝[U] (1 : ℂ)) (𝓝 1) := by
      simpa only [Complex.Gammaℝ_one, inv_one] using
        (Complex.differentiable_Gammaℝ_inv.continuous.tendsto (1 : ℂ)).mono_left
          (nhdsWithin_le_nhds (s := U))
    simpa only [inv_inv, inv_one] using hinv.inv₀ one_ne_zero

  let χ : PontryaginDual (IdeleClassGroup (𝓞 ℚ) ℚ) := 1
  let G (s : ℂ) := globalIdelicZFunction ratEtaTest (ideleClassNormTwist χ s)
  have hG : Tendsto G (𝓝[U] (1 : ℂ)) (𝓝 (G 1)) :=
    ratEtaTest_zFunction_analyticAt_one.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimit : Tendsto G (𝓝[U] (1 : ℂ)) (𝓝 (-(Real.log 2 : ℂ))) := by
    have hres := riemannZeta_residue_one.mono_left hpunctured
    have hprod := hfactor.mul (hGamma.mul hres)
    rw [mul_one, mul_one] at hprod
    apply hprod.congr'
    filter_upwards [self_mem_nhdsWithin (s := U) (a := (1 : ℂ))] with s hs
    have hre : 1 < s.re := hs
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hre
    have hZ := globalIdelicZFunction_eq_integral ratEtaTest (x := ideleClassNormTwist χ s)
    dsimp only [G]
    rw [hZ, ratEtaTest_zetaIntegral s hre]
    · rw [mul_left_comm (Complex.Gammaℝ s) (s - 1), ← mul_assoc, div_mul_cancel₀ _ hne,
        mul_assoc]
    · change 1 < quasiCharacterAbscissa (ideleClassNorm ℚ) (isProperMap_ideleClassNorm ℚ)
        ideleClassNorm_ne_one (ideleClassNormTwist χ s)
      rwa [quasiCharacterAbscissa_ideleClassNormTwist]
  exact tendsto_nhds_unique hG hlimit

end RiemannMasullo
