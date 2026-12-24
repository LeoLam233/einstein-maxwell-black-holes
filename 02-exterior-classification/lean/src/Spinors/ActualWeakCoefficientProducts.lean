import integration_tod3.SpinActualScalarLocalHMinusOneH1

/-! Local weak Leibniz rule and the genuine L² multiplication price
for a smooth coefficient on the fixed physical cube. These are
reused without derivative loss in every augmented scalar system. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

theorem cell_continuous_mul_memLp {U : Opens CubePoint}
    (hU : (U : Set CubePoint)⊆actualOpenUnitCube)
    (a u : CubePoint→ℝ) (ha : Continuous a) (hu : MemLp u 2 (cubeLebesgue.restrict U)) :
    MemLp (fun x=>a x*u x) 2 (cubeLebesgue.restrict U) := by
  let K : Set CubePoint := (Icc (0:ℝ) 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1
  have cK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨C,hC⟩ := (cK.image ha.norm).bddAbove
  apply hu.of_le_mul (ha.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=cubeLebesgue) U.isOpen.measurableSet] with x hx
  have hy := hU hx
  have hk : x∈K := ⟨⟨Ioo_subset_Icc_self hy.1.1,Ioo_subset_Icc_self hy.1.2⟩,Ioo_subset_Icc_self hy.2⟩
  change ‖a x*u x‖≤C*‖u x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC ⟨x,hk,rfl⟩) (norm_nonneg _)

theorem tested_weak_derivative_restrict_open {μ : Measure CubePoint} {Ω U : Opens CubePoint}
    (hU : (U : Set CubePoint)⊆Ω) (v : CubePoint) {f g : CubePoint→ℝ}
    (e : TestedWeakDerivative μ Ω v f g) : TestedWeakDerivative μ U v f g :=
  fun p hp=>e p ⟨hp.1,hp.2.1,hp.2.2.trans hU⟩

theorem tested_weak_derivative_smooth_mul
    {μ : Measure CubePoint} {Ω : Opens CubePoint} (v : CubePoint)
    (a u g : CubePoint→ℝ) (ha : ContDiff ℝ ∞ a)
    (iu : LocallyIntegrableOn u Ω μ) (ig : LocallyIntegrableOn g Ω μ)
    (h : TestedWeakDerivative μ Ω v u g) :
    TestedWeakDerivative μ Ω v (fun x=>a x*u x)
      (fun x=>chartDirectional v a x*u x+a x*g x) := by
  intro p hp
  have P := hp.mul_right ha
  have Q := h (fun x=>p x*a x) P
  have hq : ContDiff ℝ ∞ (chartDirectional v a) :=
    (ha.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have R : (fun x=>chartDirectional v (fun y=>p y*a y) x*u x)=
      (fun x=>(chartDirectional v p x*a x)*u x+(p x*chartDirectional v a x)*u x) := by
    funext x
    rw [chartDirectional_mul v hp.1 ha]
    ring
  rw [R,integral_add (((hp.directional v).mul_right ha).integrable_mul iu)
    ((hp.mul_right hq).integrable_mul iu)] at Q
  simp only [mul_add,←mul_assoc]
  have J : (∫ x,p x*chartDirectional v a x*u x+(p x*a x)*g x ∂μ)=
      (∫ x,p x*chartDirectional v a x*u x ∂μ)+(∫ x,(p x*a x)*g x ∂μ) :=
    integral_add ((hp.mul_right hq).integrable_mul iu) (P.integrable_mul ig)
  rw [J,Q]
  change (∫ x,p x*chartDirectional v a x*u x ∂μ) -
      ((∫ x,chartDirectional v p x*a x*u x ∂μ)+(∫ x,p x*chartDirectional v a x*u x ∂μ))=_
  ring

theorem tested_weak_derivative_finite_sum {α : Type*}
    {μ : Measure CubePoint} {Ω : Opens CubePoint} (v : CubePoint) (S : Finset α)
    (f g : α→CubePoint→ℝ)
    (fI : ∀ i∈S,LocallyIntegrableOn (f i) Ω μ) (gI : ∀ i∈S,LocallyIntegrableOn (g i) Ω μ)
    (h : ∀ i∈S,TestedWeakDerivative μ Ω v (f i) (g i)) :
    TestedWeakDerivative μ Ω v (fun x=>∑ i∈S,f i x) (fun x=>∑ i∈S,g i x) := by
  intro p hp
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i hi=>hp.integrable_mul (gI i hi)),
    integral_finsetSum _ (fun i hi=>(hp.directional v).integrable_mul (fI i hi))]
  rw [←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i hi=>h i hi p hp)

theorem tested_weak_smooth_coefficient_row {α : Type*} [Fintype α]
    {μ : Measure CubePoint} {Ω : Opens CubePoint} (v : CubePoint)
    (a u g : α→CubePoint→ℝ) (ha : ∀ i,ContDiff ℝ ∞ (a i))
    (ui : ∀ i,LocallyIntegrableOn (u i) Ω μ) (gi : ∀ i,LocallyIntegrableOn (g i) Ω μ)
    (h : ∀ i,TestedWeakDerivative μ Ω v (u i) (g i)) :
    TestedWeakDerivative μ Ω v (fun x=>∑ i,a i x*u i x)
      (fun x=>∑ i,(chartDirectional v (a i) x*u i x+a i x*g i x)) := by
  have l₁ (i : α) : LocallyIntegrableOn (fun x=>a i x*u i x) Ω μ :=
    ((ui i).continuousOn_mul (ha i).continuous.continuousOn Ω.isOpen.isLocallyClosed)
  have l₂ (i : α) : LocallyIntegrableOn (fun x=>chartDirectional v (a i) x*u i x+a i x*g i x) Ω μ :=
    (((ui i).continuousOn_mul
      (((ha i).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous.continuousOn
      Ω.isOpen.isLocallyClosed).add ((gi i).continuousOn_mul (ha i).continuous.continuousOn Ω.isOpen.isLocallyClosed))
  exact tested_weak_derivative_finite_sum v Finset.univ _ _ (fun i _=>l₁ i) (fun i _=>l₂ i)
    (fun i _=>tested_weak_derivative_smooth_mul v (a i) (u i) (g i) (ha i) (ui i) (gi i) (h i))

#print axioms cell_continuous_mul_memLp
#print axioms tested_weak_smooth_coefficient_row
end
end EMClassification.Tod3.SpinWeak
