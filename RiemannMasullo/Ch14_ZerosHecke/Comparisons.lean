module

public import RiemannMasullo.Ch05_LocalGlobal.Sec3
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Comparisons of the idelic Hecke L-functions with Mathlib's L-functions

Classical comparisons, supplementary to the paper: the finite idelic Hecke L-function of a
unitary Mathlib Hecke character is its Mathlib L-series, any meromorphic continuation of it has
the order of the continued completed L-function in the right half-plane, the trivial character
gives Dedekind zeta, and Dedekind zeta of the rationals is Riemann zeta. Nothing here rests on
an open statement. `Targets.lean` uses these to deduce the target theorems.
-/

@[expose] public noncomputable section

open Filter NumberField Set
open scoped BigOperators Topology

namespace RiemannMasullo

section Hecke

variable {K : Type*} [Field K] [NumberField K]

local notation "U[" K "]" => PontryaginDual (IdeleClassGroup (𝓞 K) K)
local notation "halfPlane" => Complex.re ⁻¹' Ioi (1 : ℝ)

/-- A unitary Mathlib Hecke character takes values in the unit circle and hence
defines a character in the Pontryagin dual of the same idele class group. -/
def unitaryHeckeCharacterToPontryaginDual (χ : HeckeCharacter (𝓞 K) K)
    (hχ : ∀ x, ‖χ x‖ = 1) : U[K] :=
  ⟨{ toFun := fun x ↦ ⟨χ x, mem_sphere_zero_iff_norm.2 (hχ x)⟩
     map_one' := Circle.ext χ.map_one
     map_mul' := fun x y ↦ Circle.ext (χ.map_mul x y) }, χ.continuous.subtype_mk _⟩

/-- Viewed as a complex-valued character via the zero norm twist, the
circle-valued character recovers the original Mathlib character. -/
theorem ideleClassNormTwist_unitaryHeckeCharacter_zero (χ : HeckeCharacter (𝓞 K) K)
    (hχ : ∀ x, ‖χ x‖ = 1) :
    ideleClassNormTwist (unitaryHeckeCharacterToPontryaginDual χ hχ) 0 = χ := by
  ext1 x
  change χ x * (_ : ℂ) ^ (0 : ℂ) = χ x
  rw [Complex.cpow_zero, mul_one]

/-- The finite idelic Hecke L-function agrees with Mathlib's Hecke L-series
on the half-plane of absolute convergence. -/
theorem finiteHeckeL_unitaryHeckeCharacter (χ : HeckeCharacter (𝓞 K) K)
    (hχ : ∀ x, ‖χ x‖ = 1) (s : halfPlane) :
    finiteHeckeL (unitaryHeckeCharacterToPontryaginDual χ hχ) s = χ.LSeries s := by
  unfold finiteHeckeL
  rw [ideleClassNormTwist_unitaryHeckeCharacter_zero]

/-- Two meromorphic functions agreeing to the right of one have the same
meromorphic germ at every point, expressed as equality on a punctured neighborhood. -/
theorem meromorphicContinuation_eventuallyEq {f g : ℂ → ℂ}
    (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) (s : ℂ) : f =ᶠ[𝓝[≠] s] g := by
  have hnear : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hzero : meromorphicOrderAt (f - g) 2 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr <|
      (hnear.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ sub_eq_zero.mpr (h z hz)
  have hs := (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ (2 : ℂ)) (mem_univ s) hzero
  exact (meromorphicOrderAt_eq_top_iff.mp hs).mono fun _ hz ↦ sub_eq_zero.mp hz

/-- The archimedean factor is holomorphic and nonvanishing in the positive
half-plane, so every meromorphic continuation of the finite L-function has
the same order there as the continued completed L-function. -/
theorem meromorphicOrderAt_finiteHeckeL_continuation (χ : U[K]) {f : ℂ → ℂ}
    (hf : MeromorphicOn f univ) (h : ∀ s : halfPlane, f s = finiteHeckeL χ s)
    {s : ℂ} (hs : 0 < s.re) :
    meromorphicOrderAt f s = meromorphicOrderAt (continuedCompletedHeckeL χ) s := by
  let L := continuedCompletedHeckeL χ
  have hL := (completedHeckeL_exists_continuation χ).choose_spec
  let G (z : ℂ) := (heckeGammaFactor χ z)⁻¹
  have hG : Differentiable ℂ G := differentiable_inv_heckeGammaFactor χ
  have hm : MeromorphicOn (fun z ↦ G z * L z) univ :=
    fun z hz ↦ (hG.analyticAt z).meromorphicAt.mul (hL.1 hz).meromorphicAt
  have he := meromorphicContinuation_eventuallyEq hf hm (fun z hz ↦ by
    rw [h ⟨z, hz⟩]
    change finiteHeckeL χ ⟨z, hz⟩ = (heckeGammaFactor χ z)⁻¹ * continuedCompletedHeckeL χ z
    rw [show continuedCompletedHeckeL χ z = completedHeckeL χ ⟨z, hz⟩ from hL.2 ⟨z, hz⟩]
    exact (inv_mul_cancel_left₀ (heckeGammaFactor_ne_zero_of_re_pos χ (zero_lt_one.trans hz)) _).symm) s
  rw [meromorphicOrderAt_congr he]
  exact meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt s) (inv_ne_zero (heckeGammaFactor_ne_zero_of_re_pos χ hs))

/-- The finite L-function of the trivial idelic character is the Dedekind
zeta series on the convergence half-plane. -/
theorem finiteHeckeL_one_eq_dedekindZeta (s : halfPlane) :
    finiteHeckeL (1 : U[K]) s = dedekindZeta K s := by
  have he := completedHeckeL_one_eq_dedekindZeta (F := K) s
  rw [← heckeGammaFactor_one] at he
  exact mul_left_cancel₀ (heckeGammaFactor_ne_zero_of_re_pos (1 : U[K])
    (zero_lt_one.trans s.property)) he

end Hecke

section Rational

/-- Mathlib's Dirichlet L-function is meromorphic on the whole plane. -/
theorem meromorphic_dirichletLFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    MeromorphicOn (DirichletCharacter.LFunction χ) univ := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · intro s _
    have ha := (DirichletCharacter.differentiable_LFunctionTrivChar₁ N).analyticAt s
    have hm : MeromorphicAt (fun z : ℂ ↦ DirichletCharacter.LFunctionTrivChar₁ N z / (z - 1)) s :=
      ha.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt
    apply hm.congr
    filter_upwards [(eventually_cofinite_ne (1 : ℂ)).filter_mono (nhdsNE_le_cofinite s)] with z hz
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)
  · exact fun s _ ↦ ((DirichletCharacter.differentiable_LFunction hχ).analyticAt s).meromorphicAt

/-- Over the rational field, the Dedekind zeta series agrees with Riemann
zeta on the half-plane of absolute convergence. -/
theorem dedekindZeta_rat_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
  have hc (n : ℕ) : Nat.card {I : Ideal (𝓞 ℚ) // I.absNorm = n} = 1 := by
    let : Unique {I : Ideal (𝓞 ℚ) // I.absNorm = n} :=
      { default := ⟨_, RatRingOfIntegers.absNorm_span_natCast n⟩
        uniq := fun I ↦ by
          apply Subtype.ext
          obtain ⟨m, hm⟩ := RatRingOfIntegers.exists_eq_span_natCast I.val
          have hmn : m = n := by simpa only [hm, RatRingOfIntegers.absNorm_span_natCast] using I.property
          simpa only [hmn] using hm }
    exact Nat.card_unique
  simpa only [dedekindZeta, hc, Nat.cast_one, Pi.one_def] using LSeries_one_eq_riemannZeta hs

end Rational

end RiemannMasullo
