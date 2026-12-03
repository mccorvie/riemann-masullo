module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4
import RiemannMasullo.AppD_SchwartzBruhat.Sec1a
import RiemannMasullo.Ch02_AdelicTheta.Sec3
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Half-density inversion of the translated orbital source test -/

public noncomputable section

open Function IsDedekindDomain NumberField Set
open scoped NNReal NumberField.AdeleRing

namespace RiemannMasullo

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Aₛ" => SAdeleRing F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "Hₛ" => sProjectedDiagonal F S
local notation "Bₛ" => SchwartzBruhat (Multiplicative Aₛ)

attribute [local instance] instSIdeleLocallyCompactSec1 instSAdeleMeasurableSpaceSec1

local instance instShiftedEtaIdeleT2 : T2Space Iₛ := (sIdeleGroup_description F S).2.1

/-- The actual translated orbital source test has the half-density inverted
quotient theta of the original lift. -/
theorem exists_sLocalTraceShiftedEta_invertedTheta
    (f : BruhatCompactSupport Iₛ) (Φ : Jₛ → ℂ)
    (hLift : ∀ g : Iₛ, HasSum (fun ξ : Hₛ ↦ f.val (ξ.val * g)) (Φ (QuotientGroup.mk g))) :
    ∃ b : Bₛ,
      (∀ u : Aₛ, b (Multiplicative.ofAdd u) = sLocalTraceEta f 1 (u - 1)) ∧
      ∀ q : Jₛ, (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) *
        sLocalAdelicThetaOnClasses F S b q = Φ q⁻¹ := by
  obtain ⟨η, hη⟩ := SLocalTraceEta.eta_test f (1 : Hₛ)
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let : T2Space Aₛ := inferInstanceAs (T2Space
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : T2Space (Multiplicative Aₛ) := ‹T2Space Aₛ›
  let : LocallyCompactSpace (Multiplicative Aₛ) := inferInstanceAs (LocallyCompactSpace Aₛ)
  let b : Bₛ := schwartzBruhatTranslate (Multiplicative.ofAdd (1 : Aₛ)) η
  have hb (u : Aₛ) : b (Multiplicative.ofAdd u) = sLocalTraceEta f 1 (u - 1) := by
    change η (Multiplicative.ofAdd (-(1 : Aₛ) + u)) = _
    rw [neg_add_eq_sub, hη]
  refine ⟨b, hb, fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hx (g : Iₛ) : b (Multiplicative.ofAdd g.val) = f.val g⁻¹ /
      (Real.sqrt ((sIdeleNorm F S g).val : ℝ) : ℂ) := by
    have hshift : (1 : Aₛ) + (g.val - 1) = g.val := by abel
    rw [hb, sLocalTraceEta, hshift, Units.val_injective.extend_apply]
    simp
  let U := (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ
  let d : U →* Iₛ := sUnitEmbedding F S
  have hd : Function.Injective d := fun _ _ h ↦ Units.ext ((sAdele_additive_quotient F S).1
    (congrArg Units.val h))
  have hr : d.range = Hₛ := by change _ = Subgroup.map _ _; rw [MonoidHom.map_range]
  let e : U ≃ Hₛ := (MonoidHom.ofInjective hd).toEquiv.trans (MulEquiv.subgroupCongr hr).toEquiv
  have he (u : U) : (e u : Iₛ) = d u := rfl
  have hn (u : U) : sIdeleNorm F S (d u * x) = sIdeleNorm F S x := by
    have hu : sIdeleNorm F S (d u) = 1 :=
      MonoidHom.mem_ker.mp ((sIdeleNorm_spec F S).2 ⟨u, rfl⟩)
    rw [map_mul, hu, one_mul]
  have hp : (∑' u : U, f.val ((d u * x)⁻¹)) = Φ (QuotientGroup.mk x)⁻¹ := by
    have hsum := ((e.trans (Equiv.inv Hₛ)).tsum_eq
      (fun ξ : Hₛ ↦ f.val (ξ.val * x⁻¹))).trans (hLift x⁻¹).tsum_eq
    rw [QuotientGroup.mk_inv] at hsum
    refine Eq.trans ?_ hsum
    apply tsum_congr
    intro u
    change f.val ((d u * x)⁻¹) = f.val (((e u : Hₛ)⁻¹ : Hₛ).val * x⁻¹)
    rw [Subgroup.coe_inv, he, mul_inv_rev, mul_comm]
  let a := ((sIdeleNorm F S x).val : ℝ)
  have ha : 0 < a := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hf : Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S (QuotientGroup.mk x)) =
      Real.sqrt a := by
    change Real.exp ((1 / 2 : ℝ) * Real.log ((sIdeleQuotientNorm F S
      (QuotientGroup.mk x)).val : ℝ)) = _
    rw [sIdeleQuotientNorm_mk, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha, mul_comm]
  rw [hf, sLocalAdelicThetaOnClasses_mk, sLocalAdelicTheta_apply, ← tsum_mul_left]
  refine Eq.trans ?_ hp
  apply tsum_congr
  intro u
  change (Real.sqrt a : ℂ) * b (Multiplicative.ofAdd (d u * x).val) = _
  rw [hx, hn u]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne')

end RiemannMasullo
