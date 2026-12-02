module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualFixedBandTraceClass
import RiemannMasullo.ForMathlib.Analysis.InnerProductSpace.Projection.Contraction

/-!
# The adjoint of a reflected coordinate map on the reflected half-line

Input L10 to the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev order
(#7354).

The order-zero data of the actual compressed operators (`sLocalReflectedPolarLineData` and
`sLocalFullReflectedGenAE` inside the cofinal theorem) contain a reflected coordinate map `T` that
is only known through its values on the theta generators and its norm. The coordinates of
`exists_sLocalFullReflectedCoordinates_uniform_orderZero` are explicit: an angular coefficient
`Q`, its left inverse `Lf` on the full band, and a unitary `U` that multiplies Fourier transforms
by the conjugate Tate phase.

* `pontryaginDual_sIdeleQuotient_eq_of_section`. A character of `Jₛ` is fixed by its restriction
  to the norm-one subgroup `J₁` and by its triviality on the section `τ` of the norm.
* `sLocalFullReflectedGenAE_apply_eq_of_mem`. Two reflected coordinate maps, for characters with
  the same restriction to `J₁` that are both trivial on `τ`, agree on every full band: they agree
  on the theta generators, and the band is the closure of the generators of its tests.
* `sLocalFullReflected_adjoint_eq_lift` (L10). For a contraction `T` with the reflected generator
  property and `r` vanishing almost everywhere on `(-∞, -log B)`, the adjoint `T* r` is
  `Lf (U* r)`, lies in the full band of radius `B`, and `T (T* r) = r`. The vector `r` is the image
  `U Q u` of a band vector `u`; on the band `T = U Q` is isometric, so a contraction's adjoint
  inverts it there (`adjoint_apply_apply_eq_of_norm_preserved`).
* `exists_sLocalFullReflectedCoordinates_adjoint_eq_lift`. The same with the coordinates taken
  from `exists_sLocalFullReflectedCoordinates_uniform_orderZero`, with the lift formula and the
  phase stated for every admissible character, so a caller holding any `χ` and `T` of the actual
  data can use it directly.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal FourierTransform NNReal NumberField.AdeleRing

namespace RiemannMasullo

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

set_option quotPrecheck false

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "d" => (Real.sqrt (Measure.real η univ) : ℂ)
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "tests(" Λ ")" =>
  sLocalPWTests (F := F) (S := S) (T := S) le_rfl (sLocalPWProductRegion S Λ)
local notation "Θ₀(" w ")" =>
  Isolated.sLocalFullPWThetaSobolevMap (F := F) (S := S) (s := 0) (a := 1 / 2) halfPos w
local notation "full(" w ", " Λ ")" =>
  Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0) le_rfl (a := 1 / 2) halfPos w Λ
local notation "include₁" =>
  (ContinuousMonoidHom.mk (Subgroup.subtype (MonoidHom.ker (sIdeleQuotientNorm F S)))
    continuous_subtype_val : J₁ →ₜ* Jₛ)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
A character of the S-idele quotient `Jₛ` is determined by its restriction to the norm-one
subgroup `J₁` together with its triviality on the section `τ` of the norm: every `q` is the
product of `q · τ(N q)⁻¹ ∈ J₁` and `τ(N q)`. -/
theorem pontryaginDual_sIdeleQuotient_eq_of_section
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    {χ χ' : PontryaginDual Jₛ} (h₁ : χ.comp include₁ = χ'.comp include₁)
    (hτχ : ∀ t, χ (QuotientGroup.mk (τ t)) = 1)
    (hτχ' : ∀ t, χ' (QuotientGroup.mk (τ t)) = 1) :
    χ = χ' := by
  ext q
  let c : Jₛ := QuotientGroup.mk (τ (sIdeleQuotientNorm F S q))
  have hc : sIdeleQuotientNorm F S c = sIdeleQuotientNorm F S q :=
    (sIdeleQuotientNorm_mk F S _).trans (hτ _)
  have hmem : q * c⁻¹ ∈ J₁ := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hc, mul_inv_cancel]
  have h := DFunLike.congr_fun h₁ ⟨q * c⁻¹, hmem⟩
  change χ (q * c⁻¹) = χ' (q * c⁻¹) at h
  have hχq : χ q = χ (q * c⁻¹) * χ c := by rw [← map_mul, inv_mul_cancel_right]
  have hχq' : χ' q = χ' (q * c⁻¹) * χ' c := by rw [← map_mul, inv_mul_cancel_right]
  rw [hχq, hχq', hτχ, hτχ', h]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
Two continuous maps `T, T' : W(0) → L²(ℝ)` with the reflected generator property
`sLocalFullReflectedGenAE`, for characters `χ, χ'` that restrict to the same `ω` on `J₁` and are
trivial on the section `τ`, agree on every full band. The characters are equal, so the maps agree
on the theta class of every test, and the full band is the closure of such classes. -/
theorem sLocalFullReflectedGenAE_apply_eq_of_mem
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ω : PontryaginDual J₁) {χ χ' : PontryaginDual Jₛ}
    (hχ : χ.comp include₁ = ω) (hsec : ∀ t, χ (QuotientGroup.mk (τ t)) = 1)
    (hχ' : χ'.comp include₁ = ω) (hsec' : ∀ t, χ' (QuotientGroup.mk (τ t)) = 1)
    {T T' : W(0) →L[ℂ] FlatL2} (hT : sLocalFullReflectedGenAE τ ω χ T)
    (hT' : sLocalFullReflectedGenAE τ ω χ' T') (B : ℝ) :
    ∀ u ∈ full(ω, B), T u = T' u := by
  obtain rfl : χ = χ' :=
    pontryaginDual_sIdeleQuotient_eq_of_section τ hτ (hχ.trans hχ'.symm) hsec hsec'
  let D : W(0) →L[ℂ] FlatL2 := T - T'
  have hker : full(ω, B) ≤ D.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ D.isClosed_ker
    rintro _ ⟨f, -, rfl⟩
    apply LinearMap.mem_ker.mpr
    change T (Θ₀(ω) f) - T' (Θ₀(ω) f) = 0
    rw [sub_eq_zero]
    exact Lp.ext ((hT f).trans (hT' f).symm)
  intro u hu
  have hz : D u = 0 := LinearMap.mem_ker.mp (hker hu)
  change T u - T' u = 0 at hz
  exact sub_eq_zero.mp hz

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
Lemma L10 of the cofinal projection comparison (#7354). Let `χ₀, Q, Lf, U` be order-zero reflected
coordinates as in `exists_sLocalFullReflectedCoordinates_uniform_orderZero`: `U Q` has the
reflected generator property for `χ₀`, `Lf (Q u) = u` on the full band of radius `B`, and `U Q`
maps that band onto the functions vanishing almost everywhere on `(-∞, -log B)`. Let `T` be any
contraction with the reflected generator property for a character `χ` with the same restriction
`ω` to `J₁`, trivial on `τ` (as in the actual order-zero data). Then for every `r` vanishing almost
everywhere on `(-∞, -log B)`, `T* r` lies in the full band, equals `Lf (U* r)`, and
`T (T* r) = r`. -/
theorem sLocalFullReflected_adjoint_eq_lift
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ω : PontryaginDual J₁) (χ₀ : PontryaginDual Jₛ) (Q : W(0) →L[ℂ] FlatL2)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0)) (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hχ₀ : χ₀.comp include₁ = ω) (hsec₀ : ∀ t, χ₀ (QuotientGroup.mk (τ t)) = 1)
    (hT₀ : sLocalFullReflectedGenAE τ ω χ₀ (U.toLinearIsometry.toContinuousLinearMap.comp Q))
    {B : ℝ} (hRec : ∀ u ∈ full(ω, B), Lf (Q u) = u)
    (hRange : Set.range (fun u : full(ω, B) ↦
        (U.toLinearIsometry.toContinuousLinearMap.comp Q) u.val) =
      {r : FlatL2 | ∀ᵐ x : ℝ ∂volume, x < -Real.log B → r x = 0})
    (χ : PontryaginDual Jₛ) (hχ : χ.comp include₁ = ω)
    (hsec : ∀ t, χ (QuotientGroup.mk (τ t)) = 1)
    (T : W(0) →L[ℂ] FlatL2) (hT : sLocalFullReflectedGenAE τ ω χ T) (hTn : ‖T‖ ≤ 1)
    (r : FlatL2) (hr : ∀ᵐ x : ℝ ∂volume, x < -Real.log B → r x = 0) :
    T.adjoint r ∈ full(ω, B) ∧ T.adjoint r = Lf (U.symm r) ∧ T (T.adjoint r) = r := by
  have hmem : r ∈ Set.range (fun u : full(ω, B) ↦
      (U.toLinearIsometry.toContinuousLinearMap.comp Q) u.val) := by
    rw [hRange]
    exact hr
  obtain ⟨⟨u, hu⟩, hur⟩ := hmem
  change U (Q u) = r at hur
  have hTu : T u = U (Q u) :=
    sLocalFullReflectedGenAE_apply_eq_of_mem τ hτ ω hχ hsec hχ₀ hsec₀ hT hT₀ B u hu
  have hIso : ‖T u‖ = ‖u‖ := by
    rw [hTu, U.norm_map, ← Lf.norm_map (Q u), hRec u hu]
  have hAdj : T.adjoint r = u := by
    rw [← hur, ← hTu]
    exact adjoint_apply_apply_eq_of_norm_preserved T hTn u hIso
  refine ⟨hAdj ▸ hu, ?_, ?_⟩
  · rw [hAdj, ← hur, U.symm_apply_apply, hRec u hu]
  · rw [hAdj, hTu, hur]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
Lemma L10 with its coordinates supplied. There are an angular coefficient `Q`, an order-zero lift
`Lf` and a unitary `U` such that for every character `χ` restricting to `ω` on `J₁` and trivial on
`τ`: `Lf v = d⁻¹ χ⁻¹ v ∘ ℓ`, `U` multiplies Fourier transforms by the conjugate Tate phase of `χ`,
and `U Q` has the reflected generator property. For every radius `B > 0`, `Lf (Q u) = u` on the
full band, and every contraction `T` with the reflected generator property for such a `χ`
satisfies, for each `r` vanishing almost everywhere on `(-∞, -log B)`: `T* r` is in the full band,
`T* r = Lf (U* r)` and `T (T* r) = r`. -/
theorem exists_sLocalFullReflectedCoordinates_adjoint_eq_lift
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (ω : PontryaginDual J₁) :
    ∃ (Q : W(0) →L[ℂ] FlatL2) (Lf : FlatL2 →ₗᵢ[ℂ] W(0)) (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2),
      ‖Q‖ ≤ 1 ∧
      (∀ χ : PontryaginDual Jₛ, χ.comp include₁ = ω →
        (∀ t, χ (QuotientGroup.mk (τ t)) = 1) →
        (∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q)) ∧
        (∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
          fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ) ∧
        sLocalFullReflectedGenAE τ ω χ (U.toLinearIsometry.toContinuousLinearMap.comp Q)) ∧
      ∀ B : ℝ, 0 < B → (∀ u ∈ full(ω, B), Lf (Q u) = u) ∧
        ∀ (χ : PontryaginDual Jₛ), χ.comp include₁ = ω →
          (∀ t, χ (QuotientGroup.mk (τ t)) = 1) →
          ∀ T : W(0) →L[ℂ] FlatL2, sLocalFullReflectedGenAE τ ω χ T → ‖T‖ ≤ 1 →
            (∀ u ∈ full(ω, B), T u = U (Q u)) ∧
            ∀ r : FlatL2, (∀ᵐ x : ℝ ∂volume, x < -Real.log B → r x = 0) →
              T.adjoint r ∈ full(ω, B) ∧ T.adjoint r = Lf (U.symm r) ∧
                T (T.adjoint r) = r := by
  obtain ⟨χ₀, Q, Lf, U, hχ₀, hsec₀, hQn, -, hLf, hU, hT₀, hBands⟩ :=
    exists_sLocalFullReflectedCoordinates_uniform_orderZero (F := F) (S := S) τ hτ ω
  refine ⟨Q, Lf, U, hQn, fun χ hχ hsec ↦ ?_, fun B hB ↦ ⟨(hBands B hB).1,
    fun χ hχ hsec T hT hTn ↦ ⟨fun u hu ↦ ?_, fun r hr ↦ ?_⟩⟩⟩
  · obtain rfl : χ = χ₀ :=
      pontryaginDual_sIdeleQuotient_eq_of_section τ hτ (hχ.trans hχ₀.symm) hsec hsec₀
    exact ⟨hLf, hU, hT₀⟩
  · exact sLocalFullReflectedGenAE_apply_eq_of_mem τ hτ ω hχ hsec hχ₀ hsec₀ hT hT₀ B u hu
  · exact sLocalFullReflected_adjoint_eq_lift τ hτ ω χ₀ Q Lf U hχ₀ hsec₀ hT₀ (hBands B hB).1
      (hBands B hB).2.2.1 χ hχ hsec T hT hTn r hr

end RiemannMasullo
