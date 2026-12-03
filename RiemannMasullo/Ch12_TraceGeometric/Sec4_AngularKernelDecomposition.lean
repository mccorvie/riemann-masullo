module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OrbitalMassContinuity
import RiemannMasullo.Ch12_TraceGeometric.Sec4_FixedAnnulusOrbit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_RadialOrbitLinear
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L1Space.Continuous
import RiemannMasullo.AppC_LCTVS.Sec1
import RiemannMasullo.AppC_LCTVS.Sec2a
import RiemannMasullo.AppD_SchwartzBruhat.Sec3b

/-!
# The orbit kernel at a fixed annulus depends continuously on the lift

Row C2 of the uniform domination of the projection defects over the angular types in Theorem
12.4.1.1 (#7354), first half. At a fixed annulus, with a modulated spatial cutoff `ρ` and a
smooth frequency profile `b`, the value at one pair of points of the orbit kernel of a compact
lift `f`, `Σ_ξ K_f(x, ξ y)`, is a continuous linear functional of `f`
(`exists_continuousLinearMap_sLocalTraceOrbitKernel`). Each term is the integral of the Fourier
transform of the translated test against a bounded symbol
(`sLocalTraceCutoffKernel_scaled_radial_fourier`), hence continuous on every Fréchet stage of
the compact tests by Fatou's lemma; the sum converges absolutely for every lift
(`exists_sLocalTrace_halfDensityOrbitKernel_fixed_annulus_data`), and the compact test space is
barrelled. This is the method of `Sec4_OrbitalMassContinuity` for the off-diagonal kernel.

Consequently the orbit kernels can be summed along every convergent series of lifts
(`hasSum_sLocalTraceOrbitKernel_of_hasSum`), in particular along the normal angular series of a
lift (`exists_sLocalTrace_normalAngularLifts_of_lift`).
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "A" => SAdeleRing F S
local notation "I" => (SAdeleRing F S)ˣ
local notation "H" => sProjectedDiagonal F S
local notation "J" => SIdeleQuotient F S
local notation "Q" => continuousSIdeleQuotientNorm F S
local notation "νA" => sAdditiveTamagawaMeasure F S
local notation "ψ" => sAdeleStandardCharacter F S
local notation "fourierA" => tamagawaFourier νA ψ
local notation "normS(" x ")" => (((sIdeleNorm F S x).val : ℝ))
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : A).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : A).2 v‖)
local notation "𝒯" => BruhatCompactSupport I
local notation "orbitOrder" => 2 * (((∑ w : InfinitePlace F, w.mult) + Fintype.card S) + 1)
local notation "raw(" f "," ρ "," b ")" =>
  sLocalTraceCutoffKernel f (fun a ↦ ((ρ (QuotientGroup.mk a) : ℝ) : ℂ))
    (fun w : A ↦ b (modS(w)))

attribute [local instance] instSAdeleMeasurableSpaceSec1 instSIdeleLocallyCompactSec1
  instSIdeleSecondCountableSec1 instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1

local instance instSIdeleT2AngularKernel : T2Space I := (sIdeleGroup_description F S).2.1

/-- The modulus of an S-adele is continuous. -/
private theorem continuous_modS : Continuous fun z : A ↦ modS(z) :=
  (continuous_finsetProd _ fun w _ ↦
    ((continuous_apply w).comp continuous_fst).norm.pow _).mul
  (continuous_finsetProd _ fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm)

/-- The standard character of the S-adeles is continuous. -/
private theorem continuous_sAdeleCharacter (c : A) :
    Continuous fun w : A ↦ (ψ (w * c) : ℂ) := by
  obtain ⟨e, he, _⟩ := sAdditiveTamagawaMeasure_selfDual F S
  let χ := e (Multiplicative.ofAdd (1 : A))
  have hχ (x : A) : χ (Multiplicative.ofAdd x) = ψ x := by simpa using he 1 x
  have h : (fun w : A ↦ (ψ (w * c) : ℂ)) = fun w ↦ (χ (Multiplicative.ofAdd (w * c)) : ℂ) :=
    funext fun w ↦ by rw [hχ]
  rw [h]
  exact continuous_subtype_val.comp
    (χ.continuous.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))

/-- On a first countable barrelled space mapped continuously and linearly into the compact
tests, one value of the radial cutoff kernel is continuous. -/
private theorem continuous_cutoffKernel_comp {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [FirstCountableTopology X]
    [BarrelledSpace ℂ X] (ι : X →ₗ[ℂ] 𝒯) (hι : Continuous ι) (ρ : I → ℂ) (b : ℝ → ℂ)
    (hb : Continuous b) {B : ℝ} (hB : ∀ t, 0 ≤ t → ‖b t‖ ≤ B) (x : I) (y : A) :
    Continuous (fun u ↦ sLocalTraceCutoffKernel (ι u) ρ (fun w ↦ b (modS(w))) x y) := by
  let : BorelSpace A := sAdeleRing_borelSpace
  let g (w : A) : ℂ := b (modS(w) / normS(x)) * (ψ (w * ((x⁻¹).val * y - 1)) : ℂ)
  have hgc : Continuous g :=
    (hb.comp (continuous_modS.div_const _)).mul (continuous_sAdeleCharacter _)
  have hgb : ∀ w, ‖g w‖ ≤ B := fun w ↦ by
    have h0 : 0 ≤ modS(w) / normS(x) := div_nonneg (by positivity) (by positivity)
    simpa [g, norm_mul] using hB _ h0
  have hlin : IsLinearMap ℂ (fun (u : X) (w : A) ↦ g w * fourierA (sLocalTraceEta (ι u) 1) w) :=
    ⟨fun u v ↦ funext fun w ↦ by
        simp only [Pi.add_apply, ι.map_add, (isLinearMap_fourierEta 1 w).map_add, mul_add],
      fun c u ↦ funext fun w ↦ by
        simp only [Pi.smul_apply, ι.map_smul, (isLinearMap_fourierEta 1 w).map_smul,
          smul_eq_mul]
        ring⟩
  have h := linearContinuous_integral_of_continuous_eval νA
    (fun u w ↦ g w * fourierA (sLocalTraceEta (ι u) 1) w) hlin
    (fun u ↦ (sLocalTraceEta_fourier_integrable (ι u) 1).bdd_mul hgc.aestronglyMeasurable
      (ae_of_all _ hgb))
    (fun w ↦ continuous_const.mul (continuous_fourierEta_comp ι hι 1 w))
  have hc : Continuous fun u ↦ (ρ x * (sLocalTraceMeasureFactor S : ℂ) / (normS(x) : ℂ)) *
      ∫ w, g w * fourierA (sLocalTraceEta (ι u) 1) w ∂νA := continuous_const.mul h.2
  refine hc.congr fun u ↦ ?_
  rw [sLocalTraceCutoffKernel_scaled_radial_fourier (ι u) ρ b x y]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  change g w * _ = _
  simp only [g]
  ring

/-- One value of the radial cutoff kernel is bounded by a continuous seminorm of the lift. -/
private theorem exists_continuous_seminorm_cutoffKernel (ρ : I → ℂ) (b : ℝ → ℂ)
    (hb : Continuous b) {B : ℝ} (hB : ∀ t, 0 ≤ t → ‖b t‖ ≤ B) (x : I) (y : A) :
    ∃ p : Seminorm ℂ 𝒯, Continuous p ∧
      ∀ f, p f = ‖sLocalTraceCutoffKernel f ρ (fun w ↦ b (modS(w))) x y‖ := by
  let Λ := (sLocalTraceCutoffKernel_radial_lift_isLinear ρ b hb hB x y).mk' _
  refine ⟨(normSeminorm ℂ ℂ).comp Λ, ?_, fun _ ↦ rfl⟩
  refine continuous_seminorm_of_isStrictLFSpace bruhatCompactSupport_strictLF _ fun U hU ↦ ?_
  have : BarrelledSpace ℂ U := isFrechetTVS_barrelled hU
  obtain ⟨_, _, hmetr, _⟩ := hU
  have : TopologicalSpace.MetrizableSpace U := hmetr
  exact (continuous_cutoffKernel_comp U.subtype continuous_subtype_val ρ b hb hB x y).norm

/-- Paper: Theorem 12.4.1.1, Step II, p. 517. At a fixed annulus, with a modulated spatial
cutoff `ρ` and a smooth frequency profile `b` with a plateau at `0`, the value at `(x, y)` of the
orbit kernel `Σ_ξ K_f(x, ξ y)` of a compact lift `f` is a continuous linear functional of `f`
(row C2 of #7354).
Reconstruction: p. 515 reduces to homogeneous tests "without loss of generality" (ERRATA I394);
summing the per-type operators over the angular series of a general test needs that the kernels
depend continuously on the lift. The proof is the one of
`exists_continuousLinearMap_fixedAnnulus_smoothMass_difference`. -/
theorem exists_continuousLinearMap_sLocalTraceOrbitKernel (b : ℝ → ℂ) {Λ ερ εb Cb : ℝ}
    {ρ : J → ℝ} (hρ : IsModulatedCutoff Q Λ ερ ρ) (hb : ContDiff ℝ orbitOrder b)
    (hε : 0 < εb) (hplateau : EqOn b (fun _ ↦ b 0) (Icc 0 εb))
    (hderiv : ∀ j ≤ orbitOrder, ∀ r, 0 ≤ r → ‖iteratedDeriv j b r‖ ≤ Cb) (x y : I) :
    ∃ E : 𝒯 →L[ℂ] ℂ, ∀ f : 𝒯,
      HasSum (fun ξ : H ↦ raw(f,ρ,b) x (ξ.val * y).val) (E f) := by
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖b t‖ ≤ Cb := by
    simpa only [iteratedDeriv_zero] using hderiv 0 (Nat.zero_le _) t ht
  have hbc : Continuous b := hb.continuous
  choose p hpc hp using fun ξ : H ↦
    exists_continuous_seminorm_cutoffKernel (fun a ↦ ((ρ (QuotientGroup.mk a) : ℝ) : ℂ)) b hbc
      hbound x (ξ.val * y).val
  have hsum (f : 𝒯) : Summable (fun ξ : H ↦ ‖raw(f,ρ,b) x (ξ.val * y).val‖) := by
    have hdata := exists_sLocalTrace_halfDensityOrbitKernel_fixed_annulus_data (s := 0) f b hρ
      le_rfl hb hε hplateau hderiv
    obtain ⟨_, κ, _, _, _, _, _, _, _, hAbs, _⟩ := hdata
    exact (hAbs x y).1
  have hlin (ξ : H) := sLocalTraceCutoffKernel_radial_lift_isLinear
    (fun a ↦ ((ρ (QuotientGroup.mk a) : ℝ) : ℂ)) b hbc hbound x (ξ.val * y).val
  have hPex : ∃ P : Finset H → Seminorm ℂ 𝒯, ∀ s, P s = ∑ ξ ∈ s, p ξ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨P, hPdef⟩ := hPex
  have hP (s : Finset H) (f : 𝒯) :
      P s f = ∑ ξ ∈ s, ‖raw(f,ρ,b) x (ξ.val * y).val‖ := by
    rw [hPdef]
    change FunLike.coeAddMonoidHom _ _ _ (∑ ξ ∈ s, p ξ) f = _
    simp only [map_sum, Finset.sum_apply, FunLike.coeAddMonoidHom_apply, hp]
  have hPc (s : Finset H) : Continuous (P s) := by
    rw [hPdef]
    exact Seminorm.continuous_finsetSum fun ξ _ ↦ hpc ξ
  have hbdd : BddAbove (range P) := by
    rw [Seminorm.bddAbove_range_iff]
    intro f
    refine ⟨∑' ξ : H, ‖raw(f,ρ,b) x (ξ.val * y).val‖, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (hP s f).trans_le ((hsum f).sum_le_tsum s fun _ _ ↦ norm_nonneg _)
  have : BarrelledSpace ℂ 𝒯 :=
    (lfSpace_quotient_properties.1 bruhatCompactSupport_strictLF).barrelled
  have hqc : Continuous ⇑(⨆ s, P s : Seminorm ℂ 𝒯) := by
    rw [Seminorm.coe_iSup_eq hbdd]
    exact Seminorm.continuous_iSup P hPc hbdd
  let E : 𝒯 →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∑' ξ : H, raw(f,ρ,b) x (ξ.val * y).val
      map_add' := fun f g ↦ by
        rw [← (hsum f).of_norm.tsum_add (hsum g).of_norm]
        exact tsum_congr fun ξ ↦ (hlin ξ).map_add f g
      map_smul' := fun a f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun ξ ↦ (hlin ξ).map_smul a f }
  have hle (f : 𝒯) : ‖E f‖ ≤ (⨆ s, P s : Seminorm ℂ 𝒯) f := by
    change ‖∑' ξ : H, raw(f,ρ,b) x (ξ.val * y).val‖ ≤ _
    refine (norm_tsum_le_tsum_norm (hsum f)).trans ?_
    refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    rw [← hP, Seminorm.iSup_apply hbdd]
    exact le_ciSup (Seminorm.bddAbove_range_iff.mp hbdd f) s
  have hc' : Continuous ((normSeminorm ℂ ℂ).comp E) := Seminorm.continuous_of_le hqc hle
  exact ⟨⟨E, (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp E fun _ ↦ hc'⟩,
    fun f ↦ (hsum f).of_norm.hasSum⟩

/-- Paper: Theorem 12.4.1.1, Step II, p. 517. Along a convergent series of compact lifts
`Σᵢ uᵢ = f`, the descended orbit kernels at a fixed annulus converge pointwise: if `κᵢ` and `κ`
are kernels on `J × J` with `κᵢ (x, y) = Σ_ξ K_{uᵢ}(x, ξ y)` and `κ (x, y) = Σ_ξ K_f(x, ξ y)`,
then `Σᵢ κᵢ (q, y) = κ (q, y)` for all `q`, `y` (row C2 of #7354).
Reconstruction: as for `exists_continuousLinearMap_sLocalTraceOrbitKernel`. -/
theorem hasSum_sLocalTraceOrbitKernel_of_hasSum (b : ℝ → ℂ) {Λ ερ εb Cb : ℝ} {ρ : J → ℝ}
    (hρ : IsModulatedCutoff Q Λ ερ ρ) (hb : ContDiff ℝ orbitOrder b) (hε : 0 < εb)
    (hplateau : EqOn b (fun _ ↦ b 0) (Icc 0 εb))
    (hderiv : ∀ j ≤ orbitOrder, ∀ r, 0 ≤ r → ‖iteratedDeriv j b r‖ ≤ Cb)
    {ι : Type*} (u : ι → 𝒯) (f : 𝒯) (hu : HasSum u f) (κ : ι → J → J → ℂ) (κf : J → J → ℂ)
    (hκ : ∀ i (x y : I), κ i (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, raw(u i,ρ,b) x (ξ.val * y).val)
    (hκf : ∀ x y : I, κf (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, raw(f,ρ,b) x (ξ.val * y).val) (q y : J) :
    HasSum (fun i ↦ κ i q y) (κf q y) := by
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨y₀, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨E, hE⟩ := exists_continuousLinearMap_sLocalTraceOrbitKernel b hρ hb hε hplateau
    hderiv x₀ y₀
  simp only [hκ, hκf, (hE _).tsum_eq]
  exact hu.mapL E

end RiemannMasullo
