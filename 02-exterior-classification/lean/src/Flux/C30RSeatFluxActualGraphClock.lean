import integration_tod3.RecoveryActualOriginalTimeNormalizationBeforeAnyStaticDevelopment
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic Recovery
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

theorem from_the_original_ADM_clock_and_true_smooth_section_alone_its_tangent_time_rows_and_Killing_time_row_are_exact
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)(sec:∀q,H.actualOrbitProjection (σ q)=q):
    letI:ChartedSpace V (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let cl:=actualRecoveryOriginalSectionClock H D σ
    ContMDiff CutModel STModel ∞ σ → ∀q,
      cl (κ q)=0 ∧ (mfderiv STModel RModel cl (κ q):TVec (κ q)→L[ℝ]ℝ) (D.a⁻¹ • H.T (κ q))=(1:ℝ) ∧
        ∀v:TangentSpace CutModel q,(mfderiv STModel RModel cl (κ q):TVec (κ q)→L[ℝ]ℝ) (mfderiv CutModel STModel κ q v)=(0:ℝ):=by
  letI:ChartedSpace V (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ cl smooth q
  letI:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  have normalized:(mfderiv STModel RModel cl (κ q):TVec (κ q)→L[ℝ]ℝ) (D.a⁻¹ • H.T (κ q))=(1:ℝ):=
    actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ smooth (σ q)
  have cld:MDifferentiableAt STModel RModel cl (κ q):=by
    by_contra hd
    rw [mfderiv_zero_of_not_mdifferentiableAt hd] at normalized
    exact zero_ne_one (show (0:ℝ)=1 from normalized)
  have kd:MDifferentiableAt CutModel STModel κ q:=
    (((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp smooth).contMDiffAt).mdifferentiableAt (by simp)
  have level(q:OrbitSpace H.flow H.outside):cl (κ q)=0:=by
    change actualRecoveryExtendDOC H 0 _ (σ q).val=0
    rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ (σ q)]
    change D.a*((D.product.symm (σ q)).1-(D.product.symm (σ (H.actualOrbitProjection (σ q)))).1)=0
    rw [sec,sub_self,mul_zero]
  refine ⟨level q,normalized,?_⟩
  intro v
  have chain:=mfderiv_comp q cld kd
  have constant:cl∘κ=(fun _=>0):=funext level
  rw [constant] at chain
  change ((mfderiv STModel RModel cl (κ q)).comp (mfderiv CutModel STModel κ q)) v=0
  rw [←chain]
  simp <;> rfl

#print axioms from_the_original_ADM_clock_and_true_smooth_section_alone_its_tangent_time_rows_and_Killing_time_row_are_exact
end
end EMClassification.Tod3.C30RSeatFlux
