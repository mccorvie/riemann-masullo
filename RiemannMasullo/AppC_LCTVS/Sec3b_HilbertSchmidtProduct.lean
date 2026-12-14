module

public import RiemannMasullo.AppC_LCTVS.Sec3b
public import RiemannMasullo.AppA_AlgebraicNT.Sec5b
public import Mathlib.MeasureTheory.Function.Holder
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Products of Hilbert–Schmidt operators

A product of Hilbert–Schmidt operators is trace class. For integral operators,
§C.3.7, p. 922 computes the trace by integrating the diagonal convolution of
the factor kernels.

The trace-class product argument was first written by ChatGPT in a local scratch file.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace RiemannMasullo

variable {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Paper: §C.3.7, p. 922. The composite of two Hilbert–Schmidt operators is trace class. -/
theorem comp_mem_traceClass (A : hilbertSchmidtOperators F G)
    (B : hilbertSchmidtOperators E F) :
    A.val.comp B.val ∈ traceClassOperators E G := by
  let T := A.val.comp B.val
  have hc : IsCompactOperator T := A.property.1.comp_clm B.val
  obtain ⟨d⟩ := (isCompactOperator_iff_nonempty_singularExpansion T).mp hc
  have hn (n : ℕ) : 0 ≤ approximationNumber T n := d.coeff_eq_approximationNumber n ▸
    (d.coeff n).coe_nonneg
  have hmono : Antitone (approximationNumber T) := by
    intro i j hij
    rw [← d.coeff_eq_approximationNumber i, ← d.coeff_eq_approximationNumber j]
    exact d.antitone_coeff hij
  have hA : Summable (fun n ↦ approximationNumber A.val n ^ (2 : ℕ)) := by
    simpa only [Real.rpow_two] using A.property.2
  have hB : Summable (fun n ↦ approximationNumber B.val n ^ (2 : ℕ)) := by
    simpa only [Real.rpow_two] using B.property.2
  have hb (n j : ℕ) (hj : n + n ≤ j) : approximationNumber T j ≤
      approximationNumber A.val n ^ 2 + approximationNumber B.val n ^ 2 := by
    refine (hmono ?_).trans ((approximationNumber_comp_le A.val B.val n n).trans ?_)
    · omega
    · nlinarith [sq_nonneg (approximationNumber A.val n - approximationNumber B.val n),
        sq_nonneg (approximationNumber A.val n), sq_nonneg (approximationNumber B.val n)]
  change IsCompactOperator T ∧ Summable (fun n ↦ approximationNumber T n ^ (1 : ℝ))
  simp only [Real.rpow_one]
  refine ⟨hc, ?_⟩
  apply Summable.even_add_odd
  · exact (hA.add hB).of_nonneg_of_le (fun _ ↦ hn _) (fun n ↦ hb n _ (by omega))
  · exact (hA.add hB).of_nonneg_of_le (fun _ ↦ hn _) (fun n ↦ hb n _ (by omega))

section

open InnerProductSpace
open scoped NNReal

/-- Bessel's inequality bounds the squared images of a finite orthonormal family
by the squared coefficients of a singular series. -/
private theorem sum_norm_sq_apply_le_of_singular_series {I J : Type*}
    (T : E →L[ℂ] F) (c : J → ℝ≥0) {u : J → E} {v : J → F}
    (hv : Orthonormal ℂ v) {e : I → E} (he : Orthonormal ℂ e)
    (hc : Summable fun j ↦ (c j : ℝ) ^ 2)
    (hT : ∀ x, HasSum (fun j ↦ ((c j : ℝ) * ⟪u j, x⟫_ℂ) • v j) (T x))
    (hu : ∀ j, ‖u j‖ = 1) (s : Finset I) :
    ∑ i ∈ s, ‖T (e i)‖ ^ 2 ≤ ∑' j, (c j : ℝ) ^ 2 := by
  let a (i : I) (j : J) := (c j : ℝ) ^ 2 * ‖⟪u j, e i⟫_ℂ‖ ^ 2
  have hsum (i : I) : HasSum (a i) (‖T (e i)‖ ^ 2) := by
    refine ((hT (e i)).norm.pow 2).congr fun t ↦ ?_
    simpa only [LinearIsometry.toSpanSingleton_apply, a, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (c _).coe_nonneg, mul_pow] using
      hv.orthogonalFamily.norm_sum (fun j ↦ (c j : ℂ) * ⟪u j, e i⟫_ℂ) t
  have hsum' : HasSum (fun j ↦ ∑ i ∈ s, a i j) (∑ i ∈ s, ‖T (e i)‖ ^ 2) :=
    hasSum_sum fun i _ ↦ hsum i
  rw [← hsum'.tsum_eq]
  refine hsum'.summable.tsum_le_tsum (fun j ↦ ?_) hc
  simp only [a, ← Finset.mul_sum]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  simpa only [norm_inner_symm (u j), hu j, one_pow] using
    he.sum_inner_products_le (s := s) (u j)

/-- Taking the adjoint exchanges the source and target in a singular series. -/
private theorem SingularExpansion.hasSum_adjoint_apply {T : E →L[ℂ] F}
    (d : SingularExpansion T) (x : F) :
    HasSum (fun j : {j // d.coeff j ≠ 0} ↦
      ((d.coeff j : ℝ) * ⟪d.target j, x⟫_ℂ) • d.source j) (T.adjoint x) := by
  have h := d.hasSum_opNorm.map
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := F))
    ContinuousLinearMap.adjoint.continuous
  refine (h.map (ContinuousLinearMap.apply ℂ E x)
    (ContinuousLinearMap.apply ℂ E x).continuous).congr_fun fun j ↦ ?_
  simp only [Function.comp_apply, map_smulₛₗ, Complex.conj_ofReal, RingHom.id_apply,
    ← rankOne_def, adjoint_rankOne, ContinuousLinearMap.apply_apply,
    rankOne_apply, smul_smul]

/-- Paper: §C.3.7, p. 922. The trace norm of a Hilbert–Schmidt product is bounded
by the product of the two Hilbert–Schmidt norms. -/
theorem schattenNorm_comp_hilbertSchmidt_le (A : hilbertSchmidtOperators F G)
    (B : hilbertSchmidtOperators E F) :
    schattenNorm (⟨A.val.comp B.val, comp_mem_traceClass A B⟩ : traceClassOperators E G) ≤
      schattenNorm A * schattenNorm B := by
  let T := A.val.comp B.val
  have hT := comp_mem_traceClass A B
  obtain ⟨d⟩ := (isCompactOperator_iff_nonempty_singularExpansion T).mp hT.1
  obtain ⟨a⟩ := (isCompactOperator_iff_nonempty_singularExpansion A.val).mp A.property.1
  obtain ⟨b⟩ := (isCompactOperator_iff_nonempty_singularExpansion B.val).mp B.property.1
  have ha : Summable fun n ↦ (a.coeff n : ℝ) ^ 2 := by
    simpa only [Real.rpow_two, a.coeff_eq_approximationNumber] using A.property.2
  have hb : Summable fun n ↦ (b.coeff n : ℝ) ^ 2 := by
    simpa only [Real.rpow_two, b.coeff_eq_approximationNumber] using B.property.2
  have hd : Summable fun n ↦ (d.coeff n : ℝ) := by
    simpa only [Real.rpow_one, d.coeff_eq_approximationNumber] using hT.2
  let J := {n // d.coeff n ≠ 0}
  have hdiagonal (i : J) : (d.coeff i : ℝ) ≤ ‖A.val.adjoint (d.target i)‖ * ‖B.val (d.source i)‖ := by
    have happly : T (d.source i) = (d.coeff i : ℂ) • d.target i := by
      rw [(d.hasSum_apply (d.source i)).unique (hasSum_single i (fun j hj ↦ by
        simp [d.orthonormal_source.inner_eq_zero hj]))]
      simp [d.orthonormal_source.norm_eq_one]
    have hinner : ⟪d.target i, T (d.source i)⟫_ℂ = (d.coeff i : ℂ) := by
      rw [happly, inner_smul_right, inner_self_eq_norm_sq_to_K, d.orthonormal_target.norm_eq_one]
      simp
    have hle := norm_inner_le_norm (𝕜 := ℂ) (A.val.adjoint (d.target i)) (B.val (d.source i))
    rw [A.val.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, hinner,
      Complex.norm_real, Real.norm_of_nonneg (d.coeff i).coe_nonneg] at hle
    exact hle
  have hsupport (c : ℕ → ℝ≥0) :
      Function.support (fun n ↦ (c n : ℝ) ^ 2) ⊆ {n | c n ≠ 0} := by
    intro n hn hz
    exact hn (by simp [hz])
  have hdsupp : Function.support (fun n ↦ (d.coeff n : ℝ)) ⊆ {n | d.coeff n ≠ 0} := by
    intro n hn hz
    exact hn (by simp [hz])
  change (∑' n, approximationNumber T n ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ _
  rw [schattenNorm, schattenNorm]
  simp only [div_one, Real.rpow_one, ← Real.sqrt_eq_rpow, Real.rpow_two,
    ← a.coeff_eq_approximationNumber, ← b.coeff_eq_approximationNumber,
    ← d.coeff_eq_approximationNumber, ← tsum_subtype_eq_of_support_subset hdsupp]
  apply (hd.subtype (fun n ↦ d.coeff n ≠ 0)).tsum_le_of_sum_le
  intro s
  calc
    ∑ i ∈ s, (d.coeff i : ℝ) ≤ ∑ i ∈ s, ‖A.val.adjoint (d.target i)‖ * ‖B.val (d.source i)‖ :=
      Finset.sum_le_sum fun i _ ↦ hdiagonal i
    _ ≤ Real.sqrt (∑ i ∈ s, ‖A.val.adjoint (d.target i)‖ ^ 2) *
        Real.sqrt (∑ i ∈ s, ‖B.val (d.source i)‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ ≤ _ := by
      apply mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · rw [← tsum_subtype_eq_of_support_subset (hsupport a.coeff)]
        exact sum_norm_sq_apply_le_of_singular_series A.val.adjoint _ a.orthonormal_source
          d.orthonormal_target (ha.subtype _) a.hasSum_adjoint_apply a.orthonormal_target.norm_eq_one s
      · rw [← tsum_subtype_eq_of_support_subset (hsupport b.coeff)]
        exact sum_norm_sq_apply_le_of_singular_series B.val _ b.orthonormal_target
          d.orthonormal_source (hb.subtype _) b.hasSum_apply b.orthonormal_source.norm_eq_one s

end

/-- Paper: §C.3.7, p. 922. A Hilbert-space endomorphism which is a product of two
Hilbert–Schmidt operators is nuclear. -/
theorem nuclear_hilbertSchmidt_comp (A : hilbertSchmidtOperators F E)
    (B : hilbertSchmidtOperators E F) : IsNuclearOperator (A.val.comp B.val) :=
  (mem_traceClassOperators_iff_isNuclearOperator _).mp (comp_mem_traceClass A B)

/-- Paper: §C.3.7, p. 922. The product of two Hilbert-Schmidt integral operators
is nuclear and its trace is the integral of their diagonal convolution.
Deviation: The multiplier is one and Fubini combines the two integrals. -/
theorem hilbertTrace_integralKernelOperator_comp_of_hilbertSchmidt {X : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [Measure.InnerRegular μ] (a b : Lp ℂ 2 (μ.prod μ)) :
    hilbertTrace ⟨(integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val,
      nuclear_hilbertSchmidt_comp _ _⟩ =
        ∫ p : X × X, a p * b p.swap ∂(μ.prod μ) :=
  hilbertTrace_integralKernelOperator_comp μ a b _

open Filter
open scoped ENNReal Topology

section Multipliers

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.InnerRegular μ]

/-- Paper: §C.3.7, p. 922. Multiplication of the output by a bounded function
multiplies the first variable of the factor kernel and preserves square integrability. -/
theorem integralKernelOperator_mul_output (a : Lp ℂ 2 (μ.prod μ)) (h : Lp ℂ ∞ μ) :
    let M := (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 h
    let weighted := fun p : X × X ↦ h p.1 * a p
    ∃ hw : MemLp weighted 2 (μ.prod μ),
      M.comp (integralKernelOperator μ a).val = (integralKernelOperator μ (hw.toLp weighted)).val := by
  intro M weighted
  have hbound : ∀ᵐ x ∂μ, ‖h x‖ₑ ≤ ‖h‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable h)]
    exact ae_le_eLpNormEssSup
  have hh : MemLp (fun p : X × X ↦ h p.1) ∞ (μ.prod μ) :=
    memLp_top_of_bound_eNorm
      ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
      ‖h‖₊ (Measure.quasiMeasurePreserving_fst.ae hbound)
  have hw : MemLp weighted 2 (μ.prod μ) :=
    (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 2 hh (Lp.memLp a)
  refine ⟨hw, ContinuousLinearMap.ext fun f ↦ Lp.ext ?_⟩
  let g := (integralKernelOperator μ a).val f
  have hmul : (M g : X → ℂ) =ᵐ[μ] fun x ↦ h x * g x :=
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder h g
  filter_upwards [hmul, integralKernelOperator_apply μ a f,
    integralKernelOperator_apply μ (hw.toLp weighted) f,
    Measure.ae_ae_of_ae_prod hw.coeFn_toLp] with x hx ha hwa hrow
  change M g x = _
  rw [hx, show g x = _ from ha.2, hwa.2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hrow] with y hy
  rw [show hw.toLp weighted (x, y) = h x * a (x, y) from hy, mul_assoc]

/-- Paper: §C.3.7, p. 922. Testing the product trace against a bounded multiplier
integrates that multiplier against the diagonal convolution. -/
theorem hilbertTrace_multiplier_integralKernelOperator_comp
    (a b : Lp ℂ 2 (μ.prod μ)) (h : Lp ℂ ∞ μ) :
    let T : nuclearEndomorphisms (Lp ℂ 2 μ) :=
      ⟨(integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val,
        nuclear_hilbertSchmidt_comp _ _⟩
    let M := (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 h
    hilbertTrace ⟨M * T.val, mul_mem_nuclearEndomorphisms_left M T⟩ =
      ∫ x, h x * (∫ z, a (x, z) * b (z, x) ∂μ) ∂μ := by
  intro T M
  obtain ⟨hw, hop⟩ := integralKernelOperator_mul_output μ a h
  let w := hw.toLp _
  have hcomp : M * T.val = (integralKernelOperator μ w).val.comp
      (integralKernelOperator μ b).val := by
    change M.comp ((integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val) = _
    rw [← ContinuousLinearMap.comp_assoc, hop]
  rw [show (⟨M * T.val, mul_mem_nuclearEndomorphisms_left M T⟩ :
      nuclearEndomorphisms (Lp ℂ 2 μ)) = ⟨_, nuclear_hilbertSchmidt_comp
        (integralKernelOperator μ w) (integralKernelOperator μ b)⟩ from Subtype.ext hcomp,
    hilbertTrace_integralKernelOperator_comp_of_hilbertSchmidt]
  have hint : Integrable (fun p : X × X ↦ w p * b p.swap) (μ.prod μ) :=
    (Lp.memLp w).integrable_mul
      ((Lp.memLp b).comp_measurePreserving Measure.measurePreserving_swap)
  rw [integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hw.coeFn_toLp] with x hx
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx] with z hz
  rw [show w (x, z) = h x * a (x, z) from hz, mul_assoc, Prod.swap_prod_mk]

end Multipliers

section HaarDiagonal

open scoped Pointwise

variable {G : Type*} [CommGroup G] [MeasurableSpace G] (μ : Measure G)

/-- Paper: §C.3.7, p. 922. Average a kernel over the square of the translate `x • U n`,
as in Definition 11.4.3.8 for locally integrable kernels. -/
def haarDiagonalAverage (U : ℕ → Set G) (k : G × G → ℂ) (n : ℕ) (x : G) : ℂ :=
  dSequenceAverage (μ.prod μ) (U n ×ˢ U n) k (x, x)

/-- Paper: Definition 11.4.3.8, p. 605. Kernels equal product-almost everywhere
have equal square averages at every stage and every center. -/
theorem haarDiagonalAverage_congr_ae (U : ℕ → Set G) {k l : G × G → ℂ}
    (h : k =ᵐ[μ.prod μ] l) (n : ℕ) (x : G) :
    haarDiagonalAverage μ U k n x = haarDiagonalAverage μ U l n x := by
  exact average_congr (ae_restrict_of_ae h)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Paper: Definition 11.4.3.8, p. 605. A locally integrable kernel is absolutely
integrable on each translated square whose defining set has compact closure. -/
theorem integrableOn_haarDiagonalAverage_rectangle (U : ℕ → Set G) {k : G × G → ℂ}
    (hk : LocallyIntegrable k (μ.prod μ)) (n : ℕ) (hc : IsCompact (closure (U n))) (x : G) :
    IntegrableOn k ((x • U n) ×ˢ (x • U n)) (μ.prod μ) := by
  exact (hk.integrableOn_isCompact ((hc.smul x).prod (hc.smul x))).mono_set
    (Set.prod_mono (Set.smul_set_mono subset_closure) (Set.smul_set_mono subset_closure))

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [μ.IsHaarMeasure]

section

open InnerProductSpace
open scoped ComplexConjugate NNReal

/-- The nonzero singular coefficients of a nuclear kernel are summable. -/
private theorem summable_singularKernel_coeff {k : Lp ℂ 2 (μ.prod μ)}
    (hT : IsNuclearOperator (integralKernelOperator μ k).val)
    (s : SingularExpansion (integralKernelOperator μ k).val) :
    Summable (fun j : {j // s.coeff j ≠ 0} ↦ (s.coeff j : ℝ)) := by
  have hc : Summable (fun n ↦ (s.coeff n : ℝ)) := by
    simpa only [Real.rpow_one, s.coeff_eq_approximationNumber] using
      ((mem_traceClassOperators_iff_isNuclearOperator _).mpr hT).2
  exact hc.subtype _

/-- The integral operator of an elementary kernel is the corresponding rank-one map. -/
private theorem integralKernelOperator_eq_smulRight_of_outerProduct {K : Lp ℂ 2 (μ.prod μ)}
    {u v : Lp ℂ 2 μ} (hK : (K : G × G → ℂ) =ᵐ[μ.prod μ]
      fun p ↦ ⟪v p.2, u p.1⟫_ℂ) :
    (integralKernelOperator μ K).val = (innerSL ℂ v).smulRight u := by
  ext f : 1
  apply Lp.ext
  filter_upwards [integralKernelOperator_apply μ K f, Measure.ae_ae_of_ae_prod hK,
    Lp.coeFn_smul ⟪v, f⟫_ℂ u] with x hx hxy hsmul
  have h : (fun y ↦ K (x, y) * f y) =ᵐ[μ] fun y ↦ u x * ⟪v y, f y⟫_ℂ := by
    filter_upwards [hxy] with y hy
    rw [show K (x, y) = ⟪v y, u x⟫_ℂ from hy, RCLike.inner_apply, RCLike.inner_apply]
    ring
  change (integralKernelOperator μ K).val f x = (⟪v, f⟫_ℂ • u : Lp ℂ 2 μ) x
  rw [hx.2, integral_congr_ae h, integral_const_mul, hsmul]
  change u x * (∫ y, ⟪v y, f y⟫_ℂ ∂μ) = ⟪v, f⟫_ℂ * u x
  rw [L2.inner_def, mul_comm]

/-- The singular tensors of a nuclear kernel sum to the kernel product-almost everywhere. -/
private theorem ae_hasSum_singularKernel {k : Lp ℂ 2 (μ.prod μ)}
    (hT : IsNuclearOperator (integralKernelOperator μ k).val)
    (s : SingularExpansion (integralKernelOperator μ k).val) :
    ∀ᵐ p ∂(μ.prod μ), HasSum (fun j : {j // s.coeff j ≠ 0} ↦
      (s.coeff j : ℂ) * s.target j p.1 * conj (s.source j p.2)) (k p) := by
  let J := {j // s.coeff j ≠ 0}
  let swap := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ Prod.swap
    (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  let e := (hilbertSchmidtOperators_equiv_Lp_prod μ μ).choose
  let L := (hilbertSchmidtOperators (Lp ℂ 2 μ) (Lp ℂ 2 μ)).subtype.comp
    (e.toLinearMap.comp swap.toLinearMap)
  let A := L.mkContinuous 1 (by
    intro K
    let T := integralKernelOperator μ K
    change ‖T.val‖ ≤ 1 * ‖K‖
    have hsq : Summable (fun n ↦ approximationNumber T.val n ^ (2 : ℕ)) := by
      simpa only [Real.rpow_two] using T.property.2
    have hbound := hsq.le_tsum 0 (fun n _ ↦ sq_nonneg (approximationNumber T.val n))
    rw [approximationNumber_zero_eq_opNorm T.val T.property.1] at hbound
    rw [one_mul, ← schattenNorm_integralKernelOperator μ K]
    change ‖T.val‖ ≤ (∑' n, approximationNumber T.val n ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg T.val)]
    exact Real.sqrt_le_sqrt (by simpa only [Real.rpow_two] using hbound))
  have hinj : Function.Injective A :=
    Subtype.val_injective.comp (e.injective.comp swap.injective)
  choose K hK hnorm using fun j : J ↦ L2.exists_outerProduct (s.target j) (s.source j)
  let Q (j : J) := (s.coeff j : ℂ) • K j
  have hQnorm (j : J) : ‖Q j‖ = (s.coeff j : ℝ) := by
    change ‖((s.coeff j : ℝ) : ℂ) • K j‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (s.coeff j).coe_nonneg, hnorm,
      s.orthonormal_target.norm_eq_one, s.orthonormal_source.norm_eq_one, mul_one, mul_one]
  have hQ : Summable (fun j ↦ ‖Q j‖) :=
    (summable_singularKernel_coeff μ hT s).congr fun j ↦ (hQnorm j).symm
  have heq : (∑' j, Q j) = k := by
    apply hinj
    refine (A.hasSum hQ.of_norm.hasSum).unique (s.hasSum_opNorm.congr_fun fun j ↦ ?_)
    have hRank : A (K j) = (innerSL ℂ (s.source j)).smulRight (s.target j) :=
      integralKernelOperator_eq_smulRight_of_outerProduct μ (hK j)
    rw [show A (Q j) = (s.coeff j : ℂ) • A (K j) from A.map_smul _ _, hRank]
  have hQa (j : J) : (Q j : G × G → ℂ) =ᵐ[μ.prod μ] fun p ↦
      (s.coeff j : ℂ) * s.target j p.1 * conj (s.source j p.2) := by
    filter_upwards [Lp.coeFn_smul (s.coeff j : ℂ) (K j), hK j] with p hp hk
    simp only [Q, hp, Pi.smul_apply, smul_eq_mul, hk, RCLike.inner_apply]
    ring
  have hsum := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hQ)
  rw [heq] at hsum
  filter_upwards [hsum, ae_all_iff.mpr hQa] with p hp hterms
  exact hp.congr_fun fun j ↦ (hterms j).symm

/-- The normalized restriction to a square is the product of the normalized
restrictions to its two sides. -/
private theorem prod_normalizedRestriction (S : Set G) :
    ((μ S)⁻¹ • μ.restrict S).prod ((μ S)⁻¹ • μ.restrict S) =
      ((μ.prod μ) (S ×ˢ S))⁻¹ • (μ.prod μ).restrict (S ×ˢ S) := by
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict,
    Measure.prod_prod]
  simp only [← pow_two, ENNReal.inv_pow]

/-- The integral of a singular tensor's modulus on a normalized square is the
coefficient times the two normalized one-variable norm integrals. -/
private theorem lintegral_eNorm_singularTerm_square {k : Lp ℂ 2 (μ.prod μ)}
    (s : SingularExpansion (integralKernelOperator μ k).val) (S : Set G)
    (j : {j // s.coeff j ≠ 0}) :
    (⨍⁻ p in S ×ˢ S, ‖(s.coeff j : ℂ) * s.target j p.1 * conj (s.source j p.2)‖ₑ ∂(μ.prod μ)) =
      (s.coeff j : ℝ≥0∞) * (⨍⁻ y in S, ‖s.target j y‖ₑ ∂μ) *
        (⨍⁻ y in S, ‖s.source j y‖ₑ ∂μ) := by
  let ν := (μ S)⁻¹ • μ.restrict S
  have hν : ν ≪ μ := Measure.smul_absolutelyContinuous.trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have ht := ((Lp.aestronglyMeasurable (s.target j)).mono_ac hν).eNorm
  have hs := ((Lp.aestronglyMeasurable (s.source j)).mono_ac hν).eNorm
  simp only [setLAverage_eq', ← prod_normalizedRestriction μ S]
  change (∫⁻ p, ‖(s.coeff j : ℂ) * s.target j p.1 * conj (s.source j p.2)‖ₑ ∂(ν.prod ν)) = _
  have hc : ‖(s.coeff j : ℂ)‖ₑ = (s.coeff j : ℝ≥0∞) := by
    rw [← ofReal_norm]
    simp [Complex.norm_real, Real.norm_of_nonneg (s.coeff j).coe_nonneg]
  simp only [eNorm_mul, hc, RCLike.eNorm_conj, mul_assoc]
  have hprod : AEMeasurable (fun p : G × G ↦ ‖s.target j p.1‖ₑ * ‖s.source j p.2‖ₑ)
      (ν.prod ν) := ht.comp_fst.mul hs.comp_snd
  rw [lintegral_const_mul'' _ hprod, lintegral_prod_mul ht hs]

/-- A rectangle's modulus average for a singular tensor is bounded by the
corresponding term in the maximal majorant. -/
private theorem setLAverage_eNorm_singularKernelTerm_le {k : Lp ℂ 2 (μ.prod μ)}
    (s : SingularExpansion (integralKernelOperator μ k).val) (U : ℕ → Set G)
    (x : G) (n : ℕ) (j : {j // s.coeff j ≠ 0}) :
    (⨍⁻ p in (x • U n) ×ˢ (x • U n),
      ‖(s.coeff j : ℂ) * s.target j p.1 * conj (s.source j p.2)‖ₑ ∂(μ.prod μ)) ≤
      (s.coeff j : ℝ≥0∞) * dSequenceMaximal μ U (s.target j) x *
        dSequenceMaximal μ U (s.source j) x := by
  rw [lintegral_eNorm_singularTerm_square]
  exact mul_le_mul' (mul_le_mul' le_rfl (le_iSup (fun n ↦
    ⨍⁻ y in x • U n, ‖s.target j y‖ₑ ∂μ) n))
    (le_iSup (fun n ↦ ⨍⁻ y in x • U n, ‖s.source j y‖ₑ ∂μ) n)

/-- The global maximal estimate bounds the L² moments uniformly on unit vectors. -/
private theorem lintegral_dSequenceMaximal_sq_le_of_norm_eq_one
    (U : ℕ → Set G) (hU : IsDPrimeSequence μ U)
    (hcompact : IsCompact (closure (U 0))) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ n, μ (U n * (U n)⁻¹) < ENNReal.ofReal C * μ (U n))
    (f : Lp ℂ 2 μ) (hf : ‖f‖ = 1) :
    (∫⁻ x, dSequenceMaximal μ U f x ^ (2 : ℝ) ∂μ) ≤
      ENNReal.ofReal (C * 2 ^ ((2 : ℝ) + 1) / (2 - 1) ^ (2 : ℝ)) := by
  have hn : eLpNorm f 2 μ = 1 := by rw [← Lp.eNorm_def, ← ofReal_norm, hf, ENNReal.ofReal_one]
  have hmem : MemLp f (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using Lp.memLp f
  simpa only [ENNReal.ofReal_ofNat, hn, ENNReal.one_rpow, mul_one] using
    dSequenceMaximal_strong_global hU hcompact hC hbound (by norm_num : (1 : ℝ) < 2) hmem

/-- Each singular tensor is product-almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_singularKernelTerm {k : Lp ℂ 2 (μ.prod μ)}
    (s : SingularExpansion (integralKernelOperator μ k).val) (j : {j // s.coeff j ≠ 0}) :
    AEStronglyMeasurable (fun p : G × G ↦
      (s.coeff j : ℂ) * s.target j p.1 * conj (s.source j p.2)) (μ.prod μ) :=
  (((Lp.aestronglyMeasurable (s.target j)).comp_fst).const_mul _).mul
    ((Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (s.source j))).comp_snd)

end

-- The D-sequence hypothesis already supplies null measurability of its difference sets.
set_option linter.unusedVariables false in
/-- Paper: §C.3.7, p. 922. On a tail whose first set has compact closure, the
one-variable maximal averages of the singular functions give a common integrable
bound for the rectangle averages of the kernel modulus. -/
theorem haarDiagonalAverage_modulus_le_singular_majorant
    (U : ℕ → Set G) (hU : IsDPrimeSequence μ U)
    (hDiff : ∀ n, NullMeasurableSet (U n * (U n)⁻¹) μ) (hcompact : IsCompact (closure (U 0)))
    (k : Lp ℂ 2 (μ.prod μ)) (hT : IsNuclearOperator (integralKernelOperator μ k).val)
    (s : SingularExpansion (integralKernelOperator μ k).val) :
    let M (f : Lp ℂ 2 μ) (x : G) := ⨆ n : ℕ, ⨍⁻ y in x • U n, ‖f y‖ₑ ∂μ
    let H (x : G) := ∑' j : {j // s.coeff j ≠ 0},
      (s.coeff j : ℝ≥0∞) * M (s.target j) x * M (s.source j) x
    AEMeasurable H μ ∧ (∫⁻ x, H x ∂μ) < ∞ ∧
      ∀ (x : G) (n : ℕ), (⨍⁻ p in (x • U n) ×ˢ (x • U n), ‖k p‖ₑ ∂(μ.prod μ)) ≤ H x := by
  intro M H
  let J := {j // s.coeff j ≠ 0}
  let c (j : J) : ℝ≥0∞ := s.coeff j
  have hM (f : Lp ℂ 2 μ) : AEMeasurable (M f) μ :=
    dSequenceMaximal_aemeasurable hU.1 hcompact ((Lp.memLp f).locallyIntegrable (by norm_num))
  have hTerm (j : J) : AEMeasurable (fun x ↦ c j * M (s.target j) x * M (s.source j) x) μ :=
    (aemeasurable_const.mul (hM _)).mul (hM _)
  refine ⟨AEMeasurable.tsum hTerm, ?_, ?_⟩
  · obtain ⟨C, hC, hbound⟩ := hU.1.2.2
    let K := ENNReal.ofReal (C * 2 ^ ((2 : ℝ) + 1) / (2 - 1) ^ (2 : ℝ))
    let D := K ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)
    have hK : K ^ (1 / 2 : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have hc : (∑' j, c j) < ∞ :=
      (ENNReal.tsum_coe_ne_top_iff_summable.2
        (NNReal.summable_coe.1 (summable_singularKernel_coeff μ hT s))).lt_top
    have hL2 (f : Lp ℂ 2 μ) (hf : ‖f‖ = 1) : (∫⁻ x, M f x ^ (2 : ℝ) ∂μ) ≤ K :=
      lintegral_dSequenceMaximal_sq_le_of_norm_eq_one μ U hU hcompact C hC
        (fun n ↦ (hbound n).2.2) f hf
    have hProd (j : J) :
        (∫⁻ x, M (s.target j) x * M (s.source j) x ∂μ) ≤ D :=
      (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (hM (s.target j)) (hM (s.source j))).trans
        (mul_le_mul' (ENNReal.rpow_le_rpow (hL2 _ (s.orthonormal_target.norm_eq_one j)) (by norm_num))
          (ENNReal.rpow_le_rpow (hL2 _ (s.orthonormal_source.norm_eq_one j)) (by norm_num)))
    change (∫⁻ x, ∑' j, c j * M (s.target j) x * M (s.source j) x ∂μ) < ∞
    rw [lintegral_tsum hTerm]
    calc
      _ ≤ ∑' j, c j * D := by
        apply tsum_le_tsum
        intro j
        simp only [mul_assoc]
        have hm : AEMeasurable (fun x ↦ M (s.target j) x * M (s.source j) x) μ :=
          (hM _).mul (hM _)
        rw [lintegral_const_mul'' _ hm]
        exact mul_le_mul' le_rfl (hProd j)
      _ < ∞ := by
        rw [ENNReal.tsum_mul_right]
        exact ENNReal.mul_lt_top hc (ENNReal.mul_ne_top hK hK).lt_top
  · intro x n
    let S := x • U n
    let F (j : J) (p : G × G) := (s.coeff j : ℂ) * s.target j p.1 * starRingEnd ℂ (s.source j p.2)
    have hF (j : J) : AEStronglyMeasurable (F j) (μ.prod μ) :=
      aestronglyMeasurable_singularKernelTerm μ s j
    rw [setLAverage_eq']
    let ν := ((μ.prod μ) (S ×ˢ S))⁻¹ • (μ.prod μ).restrict (S ×ˢ S)
    have hν : ν ≪ μ.prod μ :=
      Measure.smul_absolutelyContinuous.trans
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    change (∫⁻ p, ‖k p‖ₑ ∂ν) ≤ H x
    calc
      _ ≤ ∫⁻ p, ∑' j, ‖F j p‖ₑ ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hν.ae_le (ae_hasSum_singularKernel μ hT s)] with p hp
        exact hp.eNorm_le_of_bounded CompleteLattice.summable.hasSum (fun _ ↦ le_rfl)
      _ = ∑' j, (∫⁻ p, ‖F j p‖ₑ ∂ν) :=
        lintegral_tsum (fun j ↦ ((hF j).mono_ac hν).eNorm)
      _ ≤ H x := by
        apply tsum_le_tsum
        intro j
        change (∫⁻ p, ‖F j p‖ₑ ∂ν) ≤ c j * M (s.target j) x * M (s.source j) x
        simpa only [setLAverage_eq', dSequenceMaximal, F, ν, S, c, M] using
          setLAverage_eNorm_singularKernelTerm_le μ s U x n j

section

open scoped ComplexConjugate

/-- The translate of the product set is the square of the translate. -/
private theorem haarDiagonalAverage_eq_setAverage_square (U : ℕ → Set G) (k : G × G → ℂ)
    (n : ℕ) (x : G) :
    haarDiagonalAverage μ U k n x = ⨍ p in (x • U n) ×ˢ (x • U n), k p ∂(μ.prod μ) := by
  rw [haarDiagonalAverage, dSequenceAverage]
  rw [show (x, x) • (U n ×ˢ U n) = (x • U n) ×ˢ (x • U n) from
    Set.prodMap_image_prod (x • ·) (x • ·) (U n) (U n)]

/-- Haar invariance moves the varying rectangle to a fixed set, so measurability
in the center follows by integrating a jointly measurable function. -/
private theorem measurable_haarDiagonalAverage_of_aestronglyMeasurable
    (U : ℕ → Set G) {k : G × G → ℂ} (hk : AEStronglyMeasurable k (μ.prod μ)) (n : ℕ) :
    Measurable (haarDiagonalAverage μ U k n) := by
  obtain ⟨l, hl, hkl⟩ := hk.aemeasurable
  let R := U n ×ˢ U n
  have heq : haarDiagonalAverage μ U k n = fun x ↦
      ((μ.prod μ) R).toReal⁻¹ • ∫ p in R, l ((x, x) • p) ∂(μ.prod μ) := by
    funext x
    rw [haarDiagonalAverage_congr_ae μ U hkl, haarDiagonalAverage, dSequenceAverage,
      setAverage_eq, measureReal_def, measure_smul]
    congr 1
    exact (measurePreserving_smul (x, x) (μ.prod μ)).setIntegral_image_emb
      (measurableEmbedding_const_smul _) l R
  rw [heq]
  have hprod : Measurable (fun z : G × (G × G) ↦ l ((z.1, z.1) • z.2)) :=
    hl.comp (by fun_prop)
  exact (hprod.stronglyMeasurable.integral_prod_right'
    (ν := (μ.prod μ).restrict R)).measurable.const_smul ((μ.prod μ) R).toReal⁻¹

/-- The square average of a singular tensor factors into its one-variable averages. -/
private theorem setAverage_singularKernelTerm_square {k : Lp ℂ 2 (μ.prod μ)}
    (s : SingularExpansion (integralKernelOperator μ k).val) (S : Set G)
    (j : {j // s.coeff j ≠ 0}) :
    (⨍ p in S ×ˢ S, (s.coeff j : ℂ) * s.target j p.1 * conj (s.source j p.2) ∂(μ.prod μ)) =
      (s.coeff j : ℂ) * (⨍ y in S, s.target j y ∂μ) * conj (⨍ y in S, s.source j y ∂μ) := by
  simp only [setAverage_eq', ← prod_normalizedRestriction μ S, mul_assoc]
  rw [integral_const_mul, integral_prod_mul (s.target j) (fun y ↦ conj (s.source j y)), integral_conj]

/-- Wherever the maximal majorant is finite, the rectangle average is the sum
of the individually averaged singular tensors. -/
private theorem haarDiagonalAverage_eq_tsum_of_lt_top (U : ℕ → Set G)
    {k : Lp ℂ 2 (μ.prod μ)} (hT : IsNuclearOperator (integralKernelOperator μ k).val)
    (s : SingularExpansion (integralKernelOperator μ k).val) (x : G) (n : ℕ)
    (hH : (∑' j : {j // s.coeff j ≠ 0}, (s.coeff j : ℝ≥0∞) *
      dSequenceMaximal μ U (s.target j) x * dSequenceMaximal μ U (s.source j) x) < ∞) :
    haarDiagonalAverage μ U k n x = ∑' j : {j // s.coeff j ≠ 0},
      (s.coeff j : ℂ) * dSequenceAverage μ (U n) (s.target j) x *
        conj (dSequenceAverage μ (U n) (s.source j) x) := by
  let J := {j // s.coeff j ≠ 0}
  let S := x • U n
  let F (j : J) (p : G × G) := (s.coeff j : ℂ) * s.target j p.1 * conj (s.source j p.2)
  let ν := ((μ.prod μ) (S ×ˢ S))⁻¹ • (μ.prod μ).restrict (S ×ˢ S)
  have hν : ν ≪ μ.prod μ := Measure.smul_absolutelyContinuous.trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hf (j : J) : AEStronglyMeasurable (F j) ν :=
    (aestronglyMeasurable_singularKernelTerm μ s j).mono_ac hν
  have hi : (∑' j, ∫⁻ p, ‖F j p‖ₑ ∂ν) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum ?_) hH)
    intro j
    simpa only [setLAverage_eq'] using setLAverage_eNorm_singularKernelTerm_le μ s U x n j
  have hk : (k : G × G → ℂ) =ᵐ[ν] fun p ↦ ∑' j, F j p := by
    filter_upwards [hν.ae_le (ae_hasSum_singularKernel μ hT s)] with p hp
    exact hp.tsum_eq.symm
  rw [haarDiagonalAverage_eq_setAverage_square, setAverage_eq']
  change (∫ p, k p ∂ν) = _
  rw [integral_congr_ae hk, integral_tsum hf hi]
  apply tsum_congr
  intro j
  simpa only [setAverage_eq', dSequenceAverage] using setAverage_singularKernelTerm_square μ s S j

/-- The complex average is bounded in norm by the modulus average on its square. -/
private theorem eNorm_haarDiagonalAverage_le (U : ℕ → Set G) (k : G × G → ℂ) (n : ℕ) (x : G) :
    ‖haarDiagonalAverage μ U k n x‖ₑ ≤
      ⨍⁻ p in (x • U n) ×ˢ (x • U n), ‖k p‖ₑ ∂(μ.prod μ) := by
  rw [haarDiagonalAverage_eq_setAverage_square, setAverage_eq', setLAverage_eq']
  exact eNorm_integral_le_lintegral_eNorm k

end

/-- Paper: §C.3.7, p. 922. The Haar rectangle averages of a nuclear kernel converge
almost everywhere and in L¹ to the same class as its generating-partition averages. -/
theorem haarDiagonalAverage_tendsto_of_isNuclear (U : ℕ → Set G) (hU : IsDPrimeSequence μ U)
    (hDiff : ∀ n, NullMeasurableSet (U n * (U n)⁻¹) μ)
    (k : Lp ℂ 2 (μ.prod μ)) (hT : IsNuclearOperator (integralKernelOperator μ k).val)
    (P : KernelAveragingPartition μ) (d : Lp ℂ 1 μ)
    (hd : ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.diagonalAverage k n x) atTop (𝓝 (d x))) :
    ∃ hL1 : ∀ n, MemLp (haarDiagonalAverage μ U k n) 1 μ,
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ haarDiagonalAverage μ U k n x) atTop (𝓝 (d x))) ∧
      Tendsto (fun n ↦ (hL1 n).toLp (haarDiagonalAverage μ U k n)) atTop (𝓝 d) := by
  obtain ⟨s⟩ := (isCompactOperator_iff_nonempty_singularExpansion _).mp
    (integralKernelOperator μ k).property.1
  let J := {j // s.coeff j ≠ 0}
  let M (f : Lp ℂ 2 μ) := dSequenceMaximal μ U f
  let B (x : G) (j : J) : ℝ≥0∞ :=
    (s.coeff j : ℝ≥0∞) * M (s.target j) x * M (s.source j) x
  let H (x : G) := ∑' j, B x j
  let g (x : G) := (H x).toReal
  obtain ⟨hm, hfin, hmajor⟩ :=
    haarDiagonalAverage_modulus_le_singular_majorant μ U hU hDiff (hU.1.isCompact_closure 0) k hT s
  have hH : ∀ᵐ x ∂μ, H x < ∞ := ae_lt_top' hm hfin.ne
  have hg : Integrable g μ := integrable_toReal_of_lintegral_ne_top hm hfin.ne
  have hMeas (n : ℕ) : AEStronglyMeasurable (haarDiagonalAverage μ U k n) μ := by
    have hm' := measurable_haarDiagonalAverage_of_aestronglyMeasurable μ U (Lp.aestronglyMeasurable k) n
    exact hm'.aestronglyMeasurable
  have hNorm (n : ℕ) : ∀ᵐ x ∂μ, ‖haarDiagonalAverage μ U k n x‖ ≤ g x := by
    filter_upwards [hH] with x hx
    have hb : ‖haarDiagonalAverage μ U k n x‖ₑ ≤ H x :=
      (eNorm_haarDiagonalAverage_le μ U k n x).trans (hmajor x n)
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hx.ne hb
  let hL1 (n : ℕ) : MemLp (haarDiagonalAverage μ U k n) 1 μ :=
    memLp_one_iff_integrable.2 (hg.mono' (hMeas n) (hNorm n))
  have hDiffAvg (f : Lp ℂ 2 μ) :
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ dSequenceAverage μ (U n) f x) atTop (𝓝 (f x)) :=
    ae_tendsto_dSequenceAverage hU ((Lp.memLp f).locallyIntegrable (by norm_num))
  have hPointwise : ∀ᵐ x ∂μ, Tendsto (fun n ↦ haarDiagonalAverage μ U k n x) atTop (𝓝 (d x)) := by
    filter_upwards [hH, ae_all_iff.2 (fun j : J ↦ hDiffAvg (s.target j)),
      ae_all_iff.2 (fun j : J ↦ hDiffAvg (s.source j)),
      ae_hasSum_diagonalLimit μ P k hT s d hd] with x hx ht hs hd'
    rw [← hd'.tsum_eq]
    refine (tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal hx.ne)
      (fun j : J ↦ ?_) (Eventually.of_forall fun n j ↦ ?_)).congr fun n ↦
        (haarDiagonalAverage_eq_tsum_of_lt_top μ U hT s x n hx).symm
    · exact ((ht j).const_mul (s.coeff j : ℂ)).mul
        (Complex.continuous_conj.tendsto _ |>.comp (hs j))
    · have hb : (B x j) < ∞ := (le_tsum (B x) j).trans_lt hx
      have havg := setAverage_singularKernelTerm_square μ s (x • U n) j
      change ‖(s.coeff j : ℂ) * dSequenceAverage μ (U n) (s.target j) x *
        starRingEnd ℂ (dSequenceAverage μ (U n) (s.source j) x)‖ ≤ (B x j).toReal
      rw [dSequenceAverage, dSequenceAverage, ← havg, ← toReal_eNorm]
      refine ENNReal.toReal_mono hb.ne ?_
      refine le_trans ?_ (setLAverage_eNorm_singularKernelTerm_le μ s U x n j)
      rw [setAverage_eq', setLAverage_eq']
      exact eNorm_integral_le_lintegral_eNorm _
  refine ⟨hL1, hPointwise, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have hdom : Integrable (fun x ↦ g x + ‖d x‖) μ :=
    hg.add ((memLp_one_iff_integrable.1 (Lp.memLp d)).norm)
  have hlim : Tendsto (fun n ↦ ∫ x, ‖haarDiagonalAverage μ U k n x - d x‖ ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero, Pi.sub_apply] using
      tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ)) _
        (fun n ↦ ((hMeas n).sub (Lp.aestronglyMeasurable d)).norm) hdom
        (fun n ↦ (hNorm n).mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add hx le_rfl))
        (hPointwise.mono fun x hx ↦ by
          simpa only [Pi.sub_apply, sub_self, norm_zero] using (hx.sub_const (d x)).norm)
  refine hlim.congr fun n ↦ ?_
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub ((hL1 n).toLp _) d, (hL1 n).coeFn_toLp] with x hx hy
  simp only [hx, Pi.sub_apply, hy]

end HaarDiagonal

end RiemannMasullo
