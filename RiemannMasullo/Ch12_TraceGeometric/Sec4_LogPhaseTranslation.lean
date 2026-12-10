module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Translation of the centered logarithmic phase

The modulus can approach zero. The translation estimate pairs the inverse square
root of the modulus with the test at the same endpoint.
-/

public noncomputable section

open Filter MeasureTheory

namespace RiemannMasullo

private theorem log_sub_le_sub_mul_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) * y⁻¹ := by
  rw [← Real.log_div hx.ne' hy.ne', ← div_eq_mul_inv, sub_div, div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

/-- The logarithmic phase increment has a square-root modulus controlled by the
reciprocal square roots at its two arguments. -/
private theorem norm_logPhase_sub_le (t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ‖Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ))‖ ≤
      Real.sqrt (2 * |t|) * Real.sqrt |x - y| *
        ((Real.sqrt x)⁻¹ + (Real.sqrt y)⁻¹) := by
  let p (u : ℝ) := Complex.exp (Complex.I * ((t * Real.log u : ℝ) : ℂ))
  have hp (u : ℝ) : ‖p u‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have h2 : ‖p x - p y‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hp, hp]; norm_num)
  have hphase : p x - p y = p y *
      (Complex.exp (Complex.I * ((t * (Real.log x - Real.log y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one]
    dsimp only [p]
    rw [← Complex.exp_add]
    push_cast
    congr 2
    ring
  have h1 : ‖p x - p y‖ ≤ |t| * |Real.log x - Real.log y| := by
    rw [hphase, norm_mul, hp, one_mul, ← abs_mul, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hlog : |Real.log x - Real.log y| ≤ |x - y| * (x⁻¹ + y⁻¹) := by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (Real.log x), abs_sub_comm x,
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx hxy)),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact (log_sub_le_sub_mul_inv hy hx).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by linarith))
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact (log_sub_le_sub_mul_inv hx hy).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by linarith))
  calc
    ‖p x - p y‖ = Real.sqrt (‖p x - p y‖ * ‖p x - p y‖) :=
      (Real.sqrt_mul_self (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * (|t| * |Real.log x - Real.log y|)) := by
      exact Real.sqrt_le_sqrt (mul_le_mul h2 h1 (norm_nonneg _) (by norm_num))
    _ ≤ Real.sqrt ((2 * |t|) * (|x - y| * (x⁻¹ + y⁻¹))) := by
      rw [← mul_assoc]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ ≤ _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * |t|),
        Real.sqrt_mul (abs_nonneg _), ← mul_assoc, ← Real.sqrt_inv, ← Real.sqrt_inv]
      gcongr
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [Real.sq_sqrt (show 0 ≤ x⁻¹ by positivity),
          Real.sq_sqrt (show 0 ≤ y⁻¹ by positivity),
          mul_nonneg (Real.sqrt_nonneg x⁻¹) (Real.sqrt_nonneg y⁻¹)]


/-- The factor difference is multiplied by the smaller of the two amplitude
norms. The amplitude increment uses the common bound for the factors. -/
private theorem norm_complex_mul_sub_mul_le_min {a a' g g' : ℂ} {K : ℝ}
    (ha : ‖a‖ ≤ K) (ha' : ‖a'‖ ≤ K) :
    ‖a' * g' - a * g‖ ≤ K * ‖g' - g‖ + ‖a' - a‖ * min ‖g‖ ‖g'‖ := by
  have h₀ : ‖a' * g' - a * g‖ ≤ K * ‖g' - g‖ + ‖a' - a‖ * ‖g‖ := by
    rw [show a' * g' - a * g = a' * (g' - g) + (a' - a) * g by ring]
    calc
      _ ≤ ‖a' * (g' - g)‖ + ‖(a' - a) * g‖ := norm_add_le _ _
      _ ≤ _ := by
        simp only [Complex.norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right ha' (norm_nonneg _)) le_rfl
  have h₁ : ‖a' * g' - a * g‖ ≤ K * ‖g' - g‖ + ‖a' - a‖ * ‖g'‖ := by
    rw [show a' * g' - a * g = a * (g' - g) + (a' - a) * g' by ring]
    calc
      _ ≤ ‖a * (g' - g)‖ + ‖(a' - a) * g'‖ := norm_add_le _ _
      _ ≤ _ := by
        simp only [Complex.norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) le_rfl
  rcases le_total ‖g‖ ‖g'‖ with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- Each endpoint weight is paired with the amplitude at the same endpoint. -/
private theorem norm_complex_mul_sub_mul_le_weighted {a a' g g' : ℂ} {K B E₀ E₁ : ℝ}
    (ha : ‖a‖ ≤ K) (ha' : ‖a'‖ ≤ K) (hB : 0 ≤ B) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hfactor : ‖a' - a‖ ≤ B * (E₀ + E₁)) :
    ‖a' * g' - a * g‖ ≤ K * ‖g' - g‖ + B * (E₀ * ‖g‖ + E₁ * ‖g'‖) := by
  let r := min ‖g‖ ‖g'‖
  have hr : 0 ≤ r := le_min (norm_nonneg _) (norm_nonneg _)
  have h₀ : r ≤ ‖g‖ := min_le_left _ _
  have h₁ : r ≤ ‖g'‖ := min_le_right _ _
  calc
    _ ≤ K * ‖g' - g‖ + ‖a' - a‖ * r := norm_complex_mul_sub_mul_le_min ha ha'
    _ ≤ K * ‖g' - g‖ + B * (E₀ + E₁) * r :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor hr)
    _ = K * ‖g' - g‖ + B * (E₀ * r + E₁ * r) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h₀ hE₀) (mul_le_mul_of_nonneg_left h₁ hE₁)) hB)

/-- Interpolate a bound for an increment with the sum of its endpoint norms. -/
private theorem norm_complex_sub_le_sqrt_mul_sqrt_norm_add {g g' : ℂ} {M : ℝ}
    (h : ‖g' - g‖ ≤ M) :
    ‖g' - g‖ ≤ Real.sqrt M * (Real.sqrt ‖g‖ + Real.sqrt ‖g'‖) := by
  have hS : Real.sqrt ‖g' - g‖ ≤ Real.sqrt ‖g‖ + Real.sqrt ‖g'‖ := by
    refine (Real.sqrt_le_sqrt (norm_sub_le _ _)).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith [Real.sq_sqrt (norm_nonneg g), Real.sq_sqrt (norm_nonneg g'),
      mul_nonneg (Real.sqrt_nonneg ‖g‖) (Real.sqrt_nonneg ‖g'‖)]
  calc
    _ = Real.sqrt ‖g' - g‖ * Real.sqrt ‖g' - g‖ := (Real.mul_self_sqrt (norm_nonneg _)).symm
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt h) hS (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- A common square-root displacement factor can be taken out of the product
increment while preserving the two endpoint weights. -/
private theorem norm_complex_mul_sub_mul_le_sqrt_weighted {a a' g g' : ℂ} {K B E₀ E₁ L d : ℝ}
    (ha : ‖a‖ ≤ K) (ha' : ‖a'‖ ≤ K) (hB : 0 ≤ B)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hL : 0 ≤ L)
    (hfactor : ‖a' - a‖ ≤ B * Real.sqrt d * (E₀ + E₁))
    (hamp : ‖g' - g‖ ≤ L * d) :
    ‖a' * g' - a * g‖ ≤ Real.sqrt d *
      (K * Real.sqrt L * (Real.sqrt ‖g‖ + Real.sqrt ‖g'‖) + B * (E₀ * ‖g‖ + E₁ * ‖g'‖)) := by
  calc
    _ ≤ K * ‖g' - g‖ + B * Real.sqrt d * (E₀ * ‖g‖ + E₁ * ‖g'‖) :=
      norm_complex_mul_sub_mul_le_weighted ha ha' (mul_nonneg hB (Real.sqrt_nonneg _)) hE₀ hE₁ hfactor
    _ ≤ K * (Real.sqrt (L * d) * (Real.sqrt ‖g‖ + Real.sqrt ‖g'‖)) +
        B * Real.sqrt d * (E₀ * ‖g‖ + E₁ * ‖g'‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_complex_sub_le_sqrt_mul_sqrt_norm_add hamp) ((norm_nonneg a).trans ha)) le_rfl
    _ = _ := by rw [Real.sqrt_mul hL]; ring

/-- The centered logarithmic phase times a Lipschitz amplitude has a uniform
absolute integral and a square-root translation bound. The two singular
weights are paired with the amplitudes at their own endpoints. -/
theorem exists_centeredLogPhase_L1_translation_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd E]
    (μ : Measure E) [μ.IsAddRightInvariant] (d : ℕ) {N : E → ℝ}
    (hNm : Measurable N) (hN : ∀ᵐ x ∂μ, 0 < N x) {C : ℝ} (hC : 0 ≤ C)
    (hMod : ∀ h : E, ‖h‖ ≤ 1 → ∀ᵐ x ∂μ,
      |N (x + h) - N x| ≤ C * (1 + ‖x‖)^d * ‖h‖)
    {g : E → ℂ} (hg : Continuous g) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (hgi : Integrable g μ)
    (hgRoot : Integrable (fun x ↦ Real.sqrt ‖g x‖) μ)
    (hMoment : Integrable (fun x ↦ ((1 + ‖x‖)^d / Real.sqrt (N x)) * ‖g x‖) μ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ,
      let k (x : E) := g x * (Complex.exp (Complex.I * ((t * Real.log (N x) : ℝ) : ℂ)) - 1)
      Integrable k μ ∧ (∫ x, ‖k x‖ ∂μ) ≤ A ∧ ∀ h : E, ‖h‖ ≤ 1 →
        (∫ x, ‖k (x + h) - k x‖ ∂μ) ≤ A * (1 + Real.sqrt |t|) * Real.sqrt ‖h‖ := by
  let P (x : E) : ℝ := (1 + ‖x‖)^d
  let W (x : E) := P x / Real.sqrt (N x)
  let M (x : E) := W x * ‖g x‖
  let S (x : E) := Real.sqrt ‖g x‖
  have hMi : Integrable M μ := hMoment
  have hSi : Integrable S μ := hgRoot
  have hP (x : E) : 1 ≤ P x := one_le_pow₀ (by linarith [norm_nonneg x])
  have hP₀ (x : E) : 0 ≤ P x := zero_le_one.trans (hP x)
  have hW (x : E) : 0 ≤ W x := div_nonneg (hP₀ x) (Real.sqrt_nonneg _)
  have hM₀ (x : E) : 0 ≤ M x := mul_nonneg (hW x) (norm_nonneg _)
  have hS₀ (x : E) : 0 ≤ S x := Real.sqrt_nonneg _
  have hSqrtP (x : E) : Real.sqrt (P x) ≤ P x := by
    refine Real.sqrt_le_iff.mpr ⟨hP₀ x, ?_⟩
    nlinarith [mul_nonneg (hP₀ x) (sub_nonneg.mpr (hP x))]
  let D : ℝ := (2 : ℝ)^d
  have hD₁ : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hScale (x h : E) (hh : ‖h‖ ≤ 1) : P x ≤ D * P (x + h) := by
    have htri : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x + h) h
    dsimp only [P, D]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith [norm_nonneg (x + h)]
  let B₀ := D * Real.sqrt 2 * Real.sqrt C
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀, D]; positivity
  let J₀ : ℝ := 2 * ∫ x, ‖g x‖ ∂μ
  let J₁ : ℝ := 4 * Real.sqrt L * ∫ x, S x ∂μ
  let J₂ : ℝ := 2 * B₀ * ∫ x, M x ∂μ
  have hJ₀ : 0 ≤ J₀ := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hJ₁ : 0 ≤ J₁ := mul_nonneg (by positivity) (integral_nonneg hS₀)
  have hJ₂ : 0 ≤ J₂ := mul_nonneg (by positivity) (integral_nonneg hM₀)
  let A := J₀ + J₁ + J₂
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro t k
  let a (x : E) := Complex.exp (Complex.I * ((t * Real.log (N x) : ℝ) : ℂ)) - 1
  have hA (x : E) : ‖a x‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_I_mul_ofReal, norm_one]
    norm_num
  have hAm : Measurable a := by
    dsimp [a]
    fun_prop
  have hki : Integrable k μ := by
    change Integrable (fun x ↦ g x * a x) μ
    refine (hgi.norm.const_mul 2).mono' (hg.aestronglyMeasurable.mul hAm.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, mul_comm ‖g x‖]
    exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
  have hBase : (∫ x, ‖k x‖ ∂μ) ≤ J₀ := by
    change (∫ x, ‖k x‖ ∂μ) ≤ 2 * ∫ x, ‖g x‖ ∂μ
    rw [← integral_const_mul]
    apply integral_mono hki.norm (hgi.norm.const_mul 2)
    intro x
    change ‖g x * a x‖ ≤ 2 * ‖g x‖
    rw [norm_mul, mul_comm ‖g x‖]
    exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
  refine ⟨hki, hBase.trans (by dsimp [A]; linarith), fun h hh ↦ ?_⟩
  let B := B₀ * Real.sqrt |t|
  have hB : 0 ≤ B := mul_nonneg hB₀ (Real.sqrt_nonneg _)
  let T := measurePreserving_add_right μ h
  have hN' : ∀ᵐ x ∂μ, 0 < N (x + h) := T.quasiMeasurePreserving.ae hN
  have hPoint : ∀ᵐ x ∂μ,
      ‖k (x + h) - k x‖ ≤ Real.sqrt ‖h‖ *
        (2 * Real.sqrt L * (S x + S (x + h)) + B * (M x + M (x + h))) := by
    filter_upwards [hN, hN', hMod h hh] with x hx hx' hdiff
    have hδ : Real.sqrt |N (x + h) - N x| ≤ Real.sqrt C * Real.sqrt (P x) * Real.sqrt ‖h‖ := by
      rw [← Real.sqrt_mul hC, ← Real.sqrt_mul (mul_nonneg hC (hP₀ x))]
      exact Real.sqrt_le_sqrt hdiff
    have hE : Real.sqrt (P x) * ((Real.sqrt (N (x + h)))⁻¹ + (Real.sqrt (N x))⁻¹) ≤
        D * (W x + W (x + h)) := by
      have h₀ : Real.sqrt (P x) * (Real.sqrt (N x))⁻¹ ≤ D * W x := by
        calc
          _ ≤ P x * (Real.sqrt (N x))⁻¹ := mul_le_mul_of_nonneg_right (hSqrtP x) (by positivity)
          _ = W x := (div_eq_mul_inv _ _).symm
          _ ≤ _ := le_mul_of_one_le_left (hW x) hD₁
      have h₁ : Real.sqrt (P x) * (Real.sqrt (N (x + h)))⁻¹ ≤ D * W (x + h) := by
        calc
          _ ≤ D * P (x + h) * (Real.sqrt (N (x + h)))⁻¹ := mul_le_mul_of_nonneg_right
            ((hSqrtP x).trans (hScale x h hh)) (by positivity)
          _ = _ := by dsimp only [W]; rw [div_eq_mul_inv, mul_assoc]
      calc
        _ = Real.sqrt (P x) * (Real.sqrt (N x))⁻¹ +
            Real.sqrt (P x) * (Real.sqrt (N (x + h)))⁻¹ := by ring
        _ ≤ D * W x + D * W (x + h) := add_le_add h₀ h₁
        _ = _ := by ring
    have hPhase : ‖a (x + h) - a x‖ ≤ B * Real.sqrt ‖h‖ * (W x + W (x + h)) := by
      dsimp only [a]
      rw [sub_sub_sub_cancel_right]
      calc
        _ ≤ Real.sqrt (2 * |t|) * Real.sqrt |N (x + h) - N x| *
            ((Real.sqrt (N (x + h)))⁻¹ + (Real.sqrt (N x))⁻¹) := norm_logPhase_sub_le t hx' hx
        _ ≤ Real.sqrt (2 * |t|) * (Real.sqrt C * Real.sqrt (P x) * Real.sqrt ‖h‖) *
            ((Real.sqrt (N (x + h)))⁻¹ + (Real.sqrt (N x))⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg _)) (by positivity)
        _ = (Real.sqrt 2 * Real.sqrt C * Real.sqrt |t| * Real.sqrt ‖h‖) *
            (Real.sqrt (P x) * ((Real.sqrt (N (x + h)))⁻¹ + (Real.sqrt (N x))⁻¹)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          ring
        _ ≤ (Real.sqrt 2 * Real.sqrt C * Real.sqrt |t| * Real.sqrt ‖h‖) *
            (D * (W x + W (x + h))) := mul_le_mul_of_nonneg_left hE (by positivity)
        _ = _ := by dsimp only [B, B₀]; ring
    have hAmp : ‖g (x + h) - g x‖ ≤ L * ‖h‖ := by
      simpa only [add_sub_cancel_left] using hLip (x + h) x
    change ‖g (x + h) * a (x + h) - g x * a x‖ ≤ _
    rw [mul_comm (g (x + h)), mul_comm (g x)]
    exact norm_complex_mul_sub_mul_le_sqrt_weighted (hA x) (hA (x + h)) hB
      (hW x) (hW (x + h)) hL hPhase hAmp
  let Q (x : E) := Real.sqrt ‖h‖ * (2 * Real.sqrt L * (S x + S (x + h)) + B * (M x + M (x + h)))
  have hS' : Integrable (fun x ↦ S (x + h)) μ := T.integrable_comp_of_integrable hSi
  have hM' : Integrable (fun x ↦ M (x + h)) μ := T.integrable_comp_of_integrable hMi
  have hQa : Integrable (fun x ↦ (2 * Real.sqrt L) * (S x + S (x + h))) μ := (hSi.add hS').const_mul _
  have hQb : Integrable (fun x ↦ B * (M x + M (x + h))) μ := (hMi.add hM').const_mul _
  have hQ : Integrable Q μ := (hQa.add hQb).const_mul _
  have hStep : Integrable (fun x ↦ k (x + h) - k x) μ := (T.integrable_comp_of_integrable hki).sub hki
  calc
    _ ≤ ∫ x, Q x ∂μ := integral_mono_ae hStep.norm hQ hPoint
    _ = Real.sqrt ‖h‖ * (J₁ + J₂ * Real.sqrt |t|) := by
      dsimp only [Q]
      rw [integral_const_mul, integral_add hQa hQb, integral_const_mul, integral_const_mul,
        integral_add hSi hS', integral_add hMi hM', integral_add_right_eq_self S h,
        integral_add_right_eq_self M h]
      dsimp only [J₁, J₂, B]
      ring
    _ ≤ Real.sqrt ‖h‖ * (A + A * Real.sqrt |t|) :=
      mul_le_mul_of_nonneg_left (add_le_add (by dsimp [A]; linarith)
        (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
    _ = _ := by ring

end RiemannMasullo
