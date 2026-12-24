import TOD2_NORM_ACTUAL_RADIAL_DILATION_L2_R4
import TOD6_HORIZON_MOSER_ACTUAL_POSITIVE_ASSEMBLY_R2

/-! C30R Appendix: exact center/dilation, source and test factors for
the same real graph quotient. The r^2 scalar load, r flux load, and
bounded division by V≥r are all kept separately. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

def actualGraphDilate (z : SpaceModel) (r : ℝ) (y : SpaceModel) : SpaceModel :=
  z+r • y

def actualGraphUndilate (z : SpaceModel) (r : ℝ) (x : SpaceModel) : SpaceModel :=
  r⁻¹ • (x-z)

theorem actualGraph_dilation_undilation (z : SpaceModel) {r : ℝ} (hr : r≠0)
    (y : SpaceModel) :
    actualGraphUndilate z r (actualGraphDilate z r y)=y := by
  unfold actualGraphUndilate actualGraphDilate
  rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hr,one_smul]

theorem actualGraph_undilation_dilation (z : SpaceModel) {r : ℝ} (hr : r≠0)
    (x : SpaceModel) :
    actualGraphDilate z r (actualGraphUndilate z r x)=x := by
  unfold actualGraphUndilate actualGraphDilate
  rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
  abel

theorem actualGraph_dilation_volume_exact (z : SpaceModel) {r : ℝ} (hr : 0<r)
    (F : SpaceModel→ℝ) :
    (∫ y,F (actualGraphDilate z r y))=(r^3)⁻¹*(∫ x,F x) := by
  let G : SpaceModel→ℝ := fun y=>F (z+y)
  have dim : Module.finrank ℝ SpaceModel=3 := by simp [SpaceModel]
  have D := Measure.integral_comp_smul_of_nonneg
    (volume : Measure SpaceModel) G r (hR:=hr.le)
  change (∫ y,G (r • y))=_ at D
  rw [dim,smul_eq_mul,integral_add_left_eq_self (μ:=volume) F z] at D
  exact D

theorem actualGraph_dilated_test_derivative
    (z y : SpaceModel) {r : ℝ} (hr : r≠0)
    (ψ : SpaceModel→ℝ) (hψ : DifferentiableAt ℝ ψ y) (e : SpaceModel) :
    fderiv ℝ (ψ ∘ actualGraphUndilate z r) (actualGraphDilate z r y) e=
      (fderiv ℝ ψ y e)/r := by
  let L : SpaceModel→L[ℝ]SpaceModel := r⁻¹ • ContinuousLinearMap.id ℝ SpaceModel
  have hL : HasFDerivAt (actualGraphUndilate z r) L (actualGraphDilate z r y) :=
    (L.hasFDerivAt.comp _ ((ContinuousLinearMap.id ℝ SpaceModel).hasFDerivAt.sub_const z)).congr_fderiv
      (ContinuousLinearMap.comp_id L)
  have hQ : HasFDerivAt ψ (fderiv ℝ ψ y) (actualGraphUndilate z r (actualGraphDilate z r y)) :=
    (actualGraph_dilation_undilation z hr y).symm ▸ hψ.hasFDerivAt
  have hD := congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D e) (hQ.comp _ hL).fderiv
  rw [hD]
  simp only [L,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm]

theorem actualGraph_dilated_source_coefficient_price
    {r V σ P Q KP KQ : ℝ} (hr : 0<r) (hr₁ : r≤1) (hV : r≤V)
    (hs : |σ|=1) (hP : |P|≤KP) (hQ : |Q|≤KQ) :
    |σ*r*P/V|≤KP ∧ |σ*r^2*Q/V|≤KQ := by
  have hp : 0≤KP := (abs_nonneg P).trans hP
  have hq : 0≤KQ := (abs_nonneg Q).trans hQ
  have hV₀ : 0<V := lt_of_lt_of_le hr hV
  have hr₂ : r^2≤r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
  simp only [abs_div,abs_mul,hs,one_mul,abs_of_nonneg hr.le,abs_of_nonneg (sq_nonneg r),
    abs_of_nonneg hV₀.le]
  exact ⟨(div_le_iff₀ hV₀).2 ((mul_le_mul_of_nonneg_left hP hr.le).trans
    ((mul_le_mul_of_nonneg_right hV hp).trans_eq (mul_comm _ _))),(div_le_iff₀ hV₀).2
    ((mul_le_mul_of_nonneg_left hQ (sq_nonneg r)).trans
      ((mul_le_mul_of_nonneg_right (hr₂.trans hV) hq).trans_eq (mul_comm _ _)))⟩

theorem actualGraph_dilated_weak_source_pointwise
    (A : Ix3→Ix3→ℝ) (P c W Ψ : Ix3→ℝ) (Q ψ r σ V : ℝ)
    (hr : r≠0) (hV : V≠0) :
    (∑ i : Ix3, ((∑ j : Ix3,A i j*(σ*r*W j))+(σ*r*P i/V)*V)*Ψ i)+
        ((∑ i : Ix3,(r*c i)*(σ*r*W i))+(σ*r^2*Q/V)*V)*ψ =
      σ*r^2*((∑ i : Ix3,((∑ j : Ix3,A i j*W j)+P i)*(Ψ i/r))+
        ((∑ i : Ix3,c i*W i)+Q)*ψ) := by
  have left (i : Ix3) : (∑ j : Ix3,A i j*(σ*r*W j))=σ*r*(∑ j : Ix3,A i j*W j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have right : (∑ i : Ix3,(r*c i)*(σ*r*W i))=σ*r^2*(∑ i : Ix3,c i*W i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [left,right,div_mul_cancel₀ _ hV]
  have A₁ : (∑ i : Ix3,((σ*r*(∑ j : Ix3,A i j*W j))+σ*r*P i)*Ψ i)=
      σ*r^2*(∑ i : Ix3,((∑ j : Ix3,A i j*W j)+P i)*(Ψ i/r)) := by
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hr]
  rw [A₁]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_dilation_undilation
#print axioms EMClassification.Tod4.actualGraph_undilation_dilation
#print axioms EMClassification.Tod4.actualGraph_dilation_volume_exact
#print axioms EMClassification.Tod4.actualGraph_dilated_test_derivative
#print axioms EMClassification.Tod4.actualGraph_dilated_source_coefficient_price
#print axioms EMClassification.Tod4.actualGraph_dilated_weak_source_pointwise