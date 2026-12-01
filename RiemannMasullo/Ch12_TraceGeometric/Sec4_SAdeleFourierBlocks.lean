module

public import RiemannMasullo.Ch02_AdelicTheta.Sec1
public import RiemannMasullo.AppA_AlgebraicNT.Sec3
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

open IsDedekindDomain MeasureTheory NumberField
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical NumberField.AdeleRing

public noncomputable section

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Aₛ" => SAdeleRing F S
local notation "A∞" => InfiniteAdeleRing F
local notation "Pₛ" => ((v : S) → v.val.adicCompletion F)
local notation "νₛ" => sAdditiveTamagawaMeasure F S
local notation "ν∞" => Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)
local notation "νf" => (Measure.pi (fun v : S => finiteLocalAdditiveTamagawaMeasure F v.val))
local notation "χₛ" => sAdeleStandardCharacter F S
local notation "χ∞" => sAdeleStandardCharacter F (∅ : Finset (HeightOneSpectrum (𝓞 F)))
local notation "χv" => finiteLocalStandardCharacter F

local instance instFiniteBlocksArchCompletionMeasurable (w : InfinitePlace F) :
    MeasurableSpace w.Completion := borel _
local instance instFiniteBlocksArchCompletionBorel (w : InfinitePlace F) :
    BorelSpace w.Completion := ⟨rfl⟩
local instance instFiniteBlocksArchSecondCountable (w : InfinitePlace F) :
    SecondCountableTopology w.Completion :=
  (isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
local instance instFiniteBlocksArchCompletionHaar (w : InfinitePlace F) :
    (infiniteLocalAdditiveTamagawaMeasure F w).IsAddHaarMeasure :=
  infiniteLocalAdditiveTamagawaMeasure_haar F w
local instance instFiniteBlocksArchAdelesMeasurable : MeasurableSpace A∞ :=
  inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
local instance instFiniteBlocksFiniteCompletionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
local instance instFiniteBlocksFiniteCompletionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩
local instance instFiniteBlocksFiniteCompletionProper (v : HeightOneSpectrum (𝓞 F)) :
    ProperSpace (v.adicCompletion F) := properSpace_adicCompletion v
local instance instFiniteBlocksFiniteCompletionHaar (v : HeightOneSpectrum (𝓞 F)) :
    (finiteLocalAdditiveTamagawaMeasure F v).IsAddHaarMeasure :=
  finiteLocalAdditiveTamagawaMeasure_isAddHaar F v
local instance instFiniteBlocksSAdeleMeasurable (S : Finset (HeightOneSpectrum (𝓞 F))) :
    MeasurableSpace (SAdeleRing F S) := instMeasurableSpaceSAdeleRing F S
local instance instFiniteBlocksSAdeleBorel (S : Finset (HeightOneSpectrum (𝓞 F))) :
    BorelSpace (SAdeleRing F S) :=
  inferInstanceAs (BorelSpace (((w : InfinitePlace F) → w.Completion) ×
    ((v : S) → v.val.adicCompletion F)))

private theorem conjugate_sAdeleCharacter_product (x y : Aₛ) :
    star (χₛ (x * y) : ℂ) =
      star (χ∞ (x.1 * y.1, 0) : ℂ) * ∏ v : S, star (χv v.val (x.2 v * y.2 v) : ℂ) := by
  simp only [sAdeleStandardCharacter, Fintype.prod_empty, mul_one, Circle.coe_mul, star_mul']
  congr 1
  change (starRingEnd ℂ) (Circle.coeHom _) = _
  rw [map_prod, map_prod]
  rfl

private theorem integrable_sAdeleFourier_kernel
    {f : Aₛ → ℂ} (hf : Integrable f νₛ) (y : Aₛ) :
    Integrable (fun x : Aₛ => f x * star (χₛ (x * y) : ℂ)) νₛ := by
  obtain ⟨e, he, _⟩ := sAdditiveTamagawaMeasure_selfDual F S
  let k (x : Aₛ) : ℂ := star (χₛ (x * y) : ℂ)
  have hk : Continuous k := by
    have heq : k = fun x : Aₛ =>
        star (e (Multiplicative.ofAdd y) (Multiplicative.ofAdd x) : ℂ) := by
      funext x
      rw [he y x, mul_comm]
    rw [heq]
    exact continuous_star.comp (continuous_subtype_val.comp
      ((e (Multiplicative.ofAdd y)).continuous.comp continuous_ofAdd))
  apply hf.mono (hf.aestronglyMeasurable.mul hk.aestronglyMeasurable)
  exact ae_of_all _ fun x => by simp [k]

/-- Fubini for the actual S-local Tamagawa Fourier transform. The archimedean
slice still depends on the finite input coordinates. -/
theorem tamagawaFourier_sAdele_eq_integral_finiteBlock
    {f : Aₛ → ℂ} (hf : Integrable f νₛ) (y : Aₛ) :
    tamagawaFourier νₛ χₛ f y =
      ∫ u : Pₛ, (∫ x : A∞, f (x, u) * star (χ∞ (x * y.1, 0) : ℂ) ∂ν∞) *
        ∏ v : S, star (χv v.val (u v * y.2 v) : ℂ) ∂νf := by
  let μ : Measure A∞ := ν∞
  let ν : Measure Pₛ := νf
  let : SFinite μ := (inferInstance : SFinite ν∞)
  let : SFinite ν := (inferInstance : SFinite νf)
  let g (z : A∞ × Pₛ) := f z * star (χₛ (z * y) : ℂ)
  have hg : Integrable g (μ.prod ν) := integrable_sAdeleFourier_kernel hf y
  calc
    _ = ∫ u : Pₛ, ∫ x : A∞, g (x, u) ∂μ ∂ν := integral_prod_symm g hg
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun u => ?_)
      let a (x : A∞) := f (x, u) * star (χ∞ (x * y.1, 0) : ℂ)
      let b := ∏ v : S, star (χv v.val (u v * y.2 v) : ℂ)
      calc
        _ = ∫ x : A∞, a x * b ∂μ := by
          apply integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only [g, a, b]
          rw [conjugate_sAdeleCharacter_product, mul_assoc]
        _ = _ := integral_mul_const (μ := μ) b a


/-- An elementary finite block factors exactly, even with no smoothness assumption
on the archimedean coefficient. -/
theorem tamagawaFourier_sAdele_finiteTensor
    (a : A∞ → ℂ) (b : (v : S) → v.val.adicCompletion F → ℂ) (y : Aₛ) :
    tamagawaFourier νₛ χₛ (fun x => a x.1 * ∏ v : S, b v (x.2 v)) y =
      (∫ x : A∞, a x * star (χ∞ (x * y.1, 0) : ℂ) ∂ν∞) *
        ∏ v : S, tamagawaFourier (finiteLocalAdditiveTamagawaMeasure F v.val)
          (χv v.val) (b v) (y.2 v) := by
  let μ : Measure A∞ := ν∞
  let ν : Measure Pₛ := νf
  let : SFinite μ := (inferInstance : SFinite ν∞)
  let : SFinite ν := (inferInstance : SFinite νf)
  let A (x : A∞) := a x * star (χ∞ (x * y.1, 0) : ℂ)
  let B (v : S) (x : v.val.adicCompletion F) := b v x * star (χv v.val (x * y.2 v) : ℂ)
  have hpoint (x : Aₛ) :
      (a x.1 * ∏ v : S, b v (x.2 v)) * star (χₛ (x * y) : ℂ) =
        A x.1 * ∏ v : S, B v (x.2 v) := by
    simp only [A, B, conjugate_sAdeleCharacter_product, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _
  calc
    _ = ∫ z : A∞ × Pₛ, A z.1 * ∏ v : S, B v (z.2 v) ∂μ.prod ν :=
      integral_congr_ae (ae_of_all _ hpoint)
    _ = (∫ x : A∞, A x ∂μ) * ∫ u : Pₛ, ∏ v : S, B v (u v) ∂ν :=
      integral_prod_mul (μ := μ) (ν := ν) A (fun u : Pₛ => ∏ v : S, B v (u v))
    _ = _ := by
      rw [integral_fintype_prod_eq_prod]
      rfl

/-- A finite family of archimedean coefficients indexed by finite-place blocks
satisfies a product Fourier bound. The archimedean coefficient may depend on the
entire tuple of finite blocks. -/
theorem norm_tamagawaFourier_sAdele_finiteBlocks_le
    {J : S → Type*} (T : (v : S) → Finset (J v))
    (a : ((v : S) → J v) → A∞ → ℂ) (b : (v : S) → J v → v.val.adicCompletion F → ℂ)
    {f : Aₛ → ℂ}
    (hdecomp : ∀ x : Aₛ, f x =
      ∑ j ∈ Fintype.piFinset T, a j x.1 * ∏ v : S, b v (j v) (x.2 v))
    (haInt : ∀ j ∈ Fintype.piFinset T, Integrable (a j) ν∞)
    (hbInt : ∀ (v : S) (j : J v), j ∈ T v →
      Integrable (b v j) (finiteLocalAdditiveTamagawaMeasure F v.val))
    (y : Aₛ) (M : ℝ)
    (hM : ∀ j ∈ Fintype.piFinset T,
      ‖∫ x : A∞, a j x * star (χ∞ (x * y.1, 0) : ℂ) ∂ν∞‖ ≤ M) :
    ‖tamagawaFourier νₛ χₛ f y‖ ≤
      M * ∏ v : S, ∑ j ∈ T v, ‖tamagawaFourier (finiteLocalAdditiveTamagawaMeasure F v.val)
        (χv v.val) (b v j) (y.2 v)‖ := by
  let k (x : Aₛ) := star (χₛ (x * y) : ℂ)
  let t (j : (v : S) → J v) (x : Aₛ) := a j x.1 * ∏ v : S, b v (j v) (x.2 v)
  let p (v : S) (j : J v) : ℝ :=
    ‖tamagawaFourier (finiteLocalAdditiveTamagawaMeasure F v.val) (χv v.val) (b v j) (y.2 v)‖
  have ht (j : (v : S) → J v) (hj : j ∈ Fintype.piFinset T) : Integrable (t j) νₛ := by
    have hg : Integrable (fun z : Pₛ => ∏ v : S, b v (j v) (z v)) νf :=
      Integrable.fintype_prod_dep (fun v => hbInt v (j v) (Fintype.mem_piFinset.mp hj v))
    exact (haInt j hj).mul_prod hg
  have hs : tamagawaFourier νₛ χₛ f y =
      ∑ j ∈ Fintype.piFinset T, tamagawaFourier νₛ χₛ (t j) y := by
    change (∫ x, f x * k x ∂νₛ) = ∑ j ∈ Fintype.piFinset T, ∫ x, t j x * k x ∂νₛ
    simp_rw [hdecomp, Finset.sum_mul]
    exact integral_finsetSum _ (fun j hj => integrable_sAdeleFourier_kernel (ht j hj) y)
  calc
    _ ≤ ∑ j ∈ Fintype.piFinset T, ‖tamagawaFourier νₛ χₛ (t j) y‖ := by
      rw [hs]
      exact norm_sum_le _ _
    _ ≤ ∑ j ∈ Fintype.piFinset T, M * ∏ v : S, p v (j v) := by
      apply Finset.sum_le_sum
      intro j hj
      change ‖tamagawaFourier νₛ χₛ (fun x => a j x.1 * ∏ v : S, b v (j v) (x.2 v)) y‖ ≤ _
      rw [tamagawaFourier_sAdele_finiteTensor, norm_mul, norm_prod]
      exact mul_le_mul_of_nonneg_right (hM j hj) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.prod_univ_sum]


open TensorProduct
open scoped TensorProduct PiTensorProduct

section TensorReduction

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))

local notation "A" => SAdeleRing F S
local notation "Arch" => SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
local notation "FinLocal(" v ")" => SchwartzBruhat (Multiplicative ((v : S).val.adicCompletion F))

/-- A linear property of S-adelic tests follows from the same property for
an archimedean test times a product of local finite-place tests. -/
theorem sAdeleSchwartz_induction_on_pure (η : SchwartzBruhat (Multiplicative A))
    (P : (A → ℂ) → Prop)
    (hadd : ∀ f g, P f → P g → P (f + g)) (hsmul : ∀ (c : ℂ) f, P f → P (c • f))
    (hpure : ∀ (f : Arch) (g : (v : S) → FinLocal(v)),
      P (fun x : A ↦ f (Multiplicative.ofAdd x.1) * ∏ v, g v (Multiplicative.ofAdd (x.2 v)))) :
    P (fun x : A ↦ η (Multiplicative.ofAdd x)) := by
  obtain ⟨e, he⟩ := sAdeleSchwartz_inductiveTensor_equiv F S
  let U := (⨂[ℂ] v : S, FinLocal(v))
  let V := FinestLocallyConvex U
  let E : (Arch ⊗[ℂ] V) →ₗ[ℂ] SchwartzBruhat (Multiplicative A) := e.toLinearMap
  let L : (Arch ⊗[ℂ] V) →ₗ[ℂ] A → ℂ :=
    { toFun := fun u x ↦ E u (Multiplicative.ofAdd x)
      map_add' := by intro x y; ext z; simp [Pi.add_apply, map_add]
      map_smul' := by intro c x; ext z; simp [Pi.smul_apply, map_smul] }
  let T : U →ₗ[ℂ] V :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hTensor (u : Arch ⊗[ℂ] V) : P (L u) := by
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add]; exact hadd _ _ hu hv
    | tmul f g =>
      let M : U →ₗ[ℂ] A → ℂ := L.comp (((TensorProduct.mk ℂ Arch V) f).comp T)
      change P (M (show U from g))
      refine PiTensorProduct.induction_on (show U from g) ?_ ?_
      · intro c v
        change P (M (c • PiTensorProduct.tprod ℂ v))
        rw [map_smul]
        apply hsmul
        have h : M (PiTensorProduct.tprod ℂ v) =
            (fun x : A ↦ f (Multiplicative.ofAdd x.1) * ∏ w, v w (Multiplicative.ofAdd (x.2 w))) :=
          funext (he f v)
        exact h.symm ▸ hpure f v
      · intro g₁ g₂ h₁ h₂
        rw [map_add]
        exact hadd _ _ h₁ h₂
  have h := hTensor (e.symm η)
  change P (fun x ↦ e (e.symm η) (Multiplicative.ofAdd x)) at h
  simpa only [e.apply_symm_apply] using h


end TensorReduction


/-- A common semilocal Fourier envelope for pure tensors extends to every
Schwartz–Bruhat source, for the same family of cutoff multipliers. -/
theorem exists_uniform_tamagawaFourier_bound_of_pure
    (ρ : ℕ → Aₛ → ℂ) (L : Aₛ → ℝ)
    (hpure : ∀ (f : SchwartzBruhat (Multiplicative A∞))
        (g : (v : S) → SchwartzBruhat (Multiplicative (v.val.adicCompletion F))),
      let h (x : Aₛ) := f (Multiplicative.ofAdd x.1) * ∏ v, g v (Multiplicative.ofAdd (x.2 v))
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, Integrable (fun x ↦ ρ n x * h x) νₛ ∧
        ∀ y, ‖tamagawaFourier νₛ χₛ (fun x ↦ ρ n x * h x) y‖ ≤ C * L y)
    (η : SchwartzBruhat (Multiplicative Aₛ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, Integrable (fun x ↦ ρ n x * η (Multiplicative.ofAdd x)) νₛ ∧
      ∀ y, ‖tamagawaFourier νₛ χₛ (fun x ↦ ρ n x * η (Multiplicative.ofAdd x)) y‖ ≤ C * L y := by
  let P (f : Aₛ → ℂ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, Integrable (fun x ↦ ρ n x * f x) νₛ ∧
    ∀ y, ‖tamagawaFourier νₛ χₛ (fun x ↦ ρ n x * f x) y‖ ≤ C * L y
  apply sAdeleSchwartz_induction_on_pure S η P _ _ hpure
  · intro f g hf hg
    obtain ⟨C, hC, hCf⟩ := hf
    obtain ⟨D, hD, hDg⟩ := hg
    refine ⟨C + D, add_nonneg hC hD, fun n ↦ ⟨?_, ?_⟩⟩
    · have hAdd := (hCf n).1.add (hDg n).1
      convert hAdd using 1
      funext x
      simp only [Pi.add_apply, mul_add]
    · intro y
      have he : tamagawaFourier νₛ χₛ (fun x ↦ ρ n x * (f + g) x) y =
          tamagawaFourier νₛ χₛ (fun x ↦ ρ n x * f x) y +
          tamagawaFourier νₛ χₛ (fun x ↦ ρ n x * g x) y := by
        simp only [tamagawaFourier, Pi.add_apply, mul_add, add_mul]
        exact integral_add (integrable_sAdeleFourier_kernel (hCf n).1 y)
          (integrable_sAdeleFourier_kernel (hDg n).1 y)
      rw [he]
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ C * L y + D * L y := add_le_add ((hCf n).2 y) ((hDg n).2 y)
        _ = _ := (add_mul C D _).symm
  · intro a f hf
    obtain ⟨C, hC, hCf⟩ := hf
    have he (n : ℕ) : (fun x ↦ ρ n x * (a • f) x) = fun x ↦ a * (ρ n x * f x) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    refine ⟨‖a‖ * C, mul_nonneg (norm_nonneg _) hC, fun n ↦ ⟨?_, ?_⟩⟩
    · rw [he]
      exact (hCf n).1.const_mul a
    · intro y
      rw [he]
      have ha : tamagawaFourier νₛ χₛ (fun x ↦ a * (ρ n x * f x)) y =
          a * tamagawaFourier νₛ χₛ (fun x ↦ ρ n x * f x) y := by
        simp only [tamagawaFourier, mul_assoc, integral_const_mul]
      rw [ha, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hCf n).2 y) (norm_nonneg _)

end RiemannMasullo
