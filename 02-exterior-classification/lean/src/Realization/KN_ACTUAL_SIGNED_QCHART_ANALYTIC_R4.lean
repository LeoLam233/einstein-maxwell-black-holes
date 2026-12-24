import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_DET_R3
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_ELECTRIC_POTENTIAL_PULL_R4
import TOD2_REALIZATION_ACTUAL_ANALYTIC_PHYSICAL_RESIDUAL_ROWS_R4

/-! Real analyticity here is proved from the explicit model formulas;
no general classification input is taken analytic. The same fields stay
analytic on both sides of the true simple/double root. -/
namespace EMClassification.KNConverse
open Set Filter
open EMClassification.Tod3.ChartCovariance
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_actual_Q_positiveSigma
    (P:Parameters) (x:SpaceTimeModel) (hr:0<axisRead 1 x) :
    0<sigma P (axisRead 1 x) (1-(axisRead 2 x)^2) := by
  have H : sigma P (axisRead 1 x) (1-(axisRead 2 x)^2)=
      (axisRead 1 x)^2+P.spin^2*(axisRead 2 x)^2 := by
    unfold sigma radialA
    ring
  rw [H]
  exact add_pos_of_pos_of_nonneg (pow_pos hr 2) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem kn_actual_signed_Q_analytic_slots
    (P:Parameters) (ε:ℝ) (x:SpaceTimeModel) (hr:0<axisRead 1 x)
    (hq:0<1-(axisRead 2 x)^2) (i j:Ix4) :
    AnalyticAt ℝ (fun y=>knOriginalSignedQMetric P ε y i j) x := by
  let r := axisRead (1:Ix4)
  let S := fun z:SpaceTimeModel=>1-(axisRead 2 z)^2
  let σ := fun z=>sigma P (r z) (S z)
  let A := fun z=>radialA P (r z)
  let Δ := fun z=>radialDelta P (r z)
  have R : AnalyticAt ℝ (fun z=>r z) x := r.analyticAt x
  have Sa : AnalyticAt ℝ S x := analyticAt_const.sub (((axisRead 2).analyticAt x).pow 2)
  have Aa : AnalyticAt ℝ A x := (R.pow 2).add analyticAt_const
  have Da : AnalyticAt ℝ Δ x := (Aa.sub (analyticAt_const.mul R)).add analyticAt_const
  have G : AnalyticAt ℝ σ x := Aa.sub (analyticAt_const.mul Sa)
  have H : σ x≠0 := (kn_actual_Q_positiveSigma P x hr).ne'
  have S0 : S x≠0 := hq.ne'
  let C := fun z=>knOriginalSignedQFrame P (r z) (S z)
  let M := fun z=>knOriginalSignedQFrameMetric P ε (r z) (S z)
  have L (a b:Ix4) : AnalyticAt ℝ (fun z=>C z a b) x := by
    fin_cases a <;> fin_cases b <;>
      simp only [C,knOriginalSignedQFrame,Matrix.of_apply] <;>
      first | exact analyticAt_const | exact Aa | exact ((analyticAt_const : AnalyticAt ℝ (fun _ : SpaceTimeModel=>-P.spin) x).mul Sa)
  have J (a b:Ix4) : AnalyticAt ℝ (fun z=>M z a b) x := by
    fin_cases a <;> fin_cases b <;>
      simp only [M,knOriginalSignedQFrameMetric,Matrix.of_apply] <;>
      first | exact analyticAt_const | exact Da.neg.div G H | exact G.div Sa S0 | exact Sa.div G H
  change AnalyticAt ℝ (fun z=>((C z).transpose * M z * C z) i j) x
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact original_actual_finite_sum_analytic Finset.univ _ x fun a _=>
    (original_actual_finite_sum_analytic Finset.univ _ x fun b _=>(L b i).mul (J b a)).mul (L a j)

theorem kn_actual_signed_Q_potential_analytic
    (P:Parameters) (x:SpaceTimeModel) (hr:0<axisRead 1 x) (i:Ix4) :
    AnalyticAt ℝ (fun y=>knOriginalWrittenElectricPotential P y i) x := by
  let r := axisRead (1:Ix4)
  let S := fun z:SpaceTimeModel=>1-(axisRead 2 z)^2
  have R : AnalyticAt ℝ (fun z=>r z) x := r.analyticAt x
  have A : AnalyticAt ℝ S x := analyticAt_const.sub (((axisRead 2).analyticAt x).pow 2)
  have Sa : AnalyticAt ℝ (fun z=>sigma P (r z) (S z)) x :=
    ((R.pow 2).add analyticAt_const).sub (analyticAt_const.mul A)
  have S0 := (kn_actual_Q_positiveSigma P x hr).ne'
  have E : (fun y=>knOriginalWrittenElectricPotential P y i)=(fun y=>
      -P.charge * r y/sigma P (r y) (S y)*
        ((if i=0 then 1 else 0)-P.spin*S y*(if i=3 then 1 else 0))) := by
    funext y
    exact kn_actual_original_real_electric_potential_slots P y i
  rw [E]
  exact ((analyticAt_const.mul R).div Sa S0).mul
    (analyticAt_const.sub ((analyticAt_const.mul A).mul analyticAt_const))

theorem kn_actual_signed_Q_electric_Faraday_analytic
    (P:Parameters) (x:SpaceTimeModel) (hr:0<axisRead 1 x) (i j:Ix4) :
    AnalyticAt ℝ (fun y=>knOriginalWrittenElectricField P y i j) x := by
  unfold knOriginalWrittenElectricField
  exact (original_actual_partial_analytic _ _ _ (kn_actual_signed_Q_potential_analytic P x hr j)).sub
    (original_actual_partial_analytic _ _ _ (kn_actual_signed_Q_potential_analytic P x hr i))

theorem kn_actual_analytic_inverse_and_det
    (g:Cov2) (x:SpaceTimeModel)
    (G:∀ i j:Ix4,AnalyticAt ℝ (fun y=>g y i j) x) (H:(g x).det≠0) :
    AnalyticAt ℝ (fun y=>(g y).det) x ∧
      ∀ i j:Ix4,AnalyticAt ℝ (fun y=>((g y)⁻¹) i j) x := by
  have D (G0:Cov2) (gg:∀ i j:Ix4,AnalyticAt ℝ (fun y=>G0 y i j) x) :
      AnalyticAt ℝ (fun y=>(G0 y).det) x := by
    simp only [Matrix.det_apply']
    refine original_actual_finite_sum_analytic Finset.univ _ x fun π _=>analyticAt_const.mul ?_
    have L (s:Finset Ix4) : AnalyticAt ℝ (fun y=>∏ i∈s,G0 y (π i) i) x := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact analyticAt_const
      | insert i s hi IH =>
        simp only [Finset.prod_insert hi]
        exact (gg (π i) i).mul IH
    exact L Finset.univ
  refine ⟨D g G,fun i j=>?_⟩
  let T : Cov2 := fun y=>(g y).updateRow j (Pi.single i 1)
  have Td (a b:Ix4) : AnalyticAt ℝ (fun y=>T y a b) x := by
    by_cases E:a=j
    · simp only [T,Matrix.updateRow_apply,E,ite_true]
      exact analyticAt_const
    · simpa only [T,Matrix.updateRow_apply,E,ite_false] using G a b
  have E : (fun y=>((g y)⁻¹) i j)=(fun y=>(g y).det⁻¹*(T y).det) := by
    funext y
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    change (g y).det⁻¹*(g y).adjugate i j=_
    rw [Matrix.adjugate_apply]
  rw [E]
  exact ((D g G).inv H).mul (D T Td)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_analytic_slots
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_electric_Faraday_analytic
#print axioms EMClassification.KNConverse.kn_actual_analytic_inverse_and_det
