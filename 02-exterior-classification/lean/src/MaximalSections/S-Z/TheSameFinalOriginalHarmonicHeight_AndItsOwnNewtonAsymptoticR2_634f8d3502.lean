import C30RTod5TheActualFinalOriginalHarmonicHeightKeepsItsOneLimitAndItsOwnFullTwoWrittenJetsR3
import C30RTod5TheSameOriginalPhysicalADMTailAndItsPressureOwnTheActualFlatSourceWithoutAnExtraConformalPriceR4

namespace EMClassification.Tod4
open Set Filter Function Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux Tod3.RestNewton
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "Q" => C30RBase H

theorem c30rTod5_the_actual_final_uncut_physical_graph_pays_its_own_flat_source_and_Newton_profile_in_the_same_original_harmonic_chart
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(mp:0<N.sameADMMass)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q SpaceModel)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(b:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e b)
    (u:Q→ℝ)(gap:∀y∈H.outside,c30rOriginalF H y<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiff CutModel RModel ∞ u→(∀q:Q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H u q))→
    ∃ vInf:ℝ,let v:=fun x=>u (k.symm x)-vInf
      RestActualExteriorFirstJetRate v (1/2:ℝ) ∧
      ∃ S R A:ℝ,1≤S ∧ S<R ∧ 0≤A ∧
        ContDiffOn ℝ ∞ v (restActualExteriorOpen S) ∧
        (∀x:SpaceModel,2*R<‖x‖→
          |graphCoreLaplacian v x|≤A*((1+Real.log ‖x‖)^4*‖x‖^(-(7/2):ℝ)) ∧
          ∀i j,|graphCoreHessian v x i j|≤A*‖x‖^(-(5/2):ℝ)) ∧
        ∃ B≥0,let c:=actualRestCriticalCoefficient (restOuterFilledTail R v)
          ∀x:SpaceModel,2*R<‖x‖→|v x-c*‖x‖⁻¹|≤B*‖x‖^(-(4/3):ℝ) ∧
            ∀i,|graphDir (endUnitAxis i) v x+c*‖x‖^(-3:ℝ)*x i|≤B*‖x‖^(-(7/3):ℝ):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro us law
  obtain ⟨c,first,S,S1,A,A0,body⟩:=
    c30rTod5_the_same_final_original_harmonic_height_has_one_limit_its_own_half_rate_Hessian_and_its_true_density_equation
      N Qe unit mp qa qb qψ k e b AF u gap us law
  let v:=fun x=>u (k.symm x)-c
  obtain ⟨T,TS,B,B0,src⟩:=c30rTod5_the_same_original_raw_ADM_fields_and_the_given_physical_height_pay_their_flat_source
    N mp v S A S1 A0 (fun x hx=>let q:=body x hx;⟨q.1,q.2.1,q.2.2.2⟩) first
  let R:=T+1
  have SR:S<R:=TS.trans_lt (lt_add_one _)
  have R1:1≤R:=S1.trans SR.le
  have rt:T≤2*R:=by dsimp only [R] at R1 ⊢;linarith only [R1]
  have cv:ContDiffOn ℝ ∞ v (restActualExteriorOpen S):=fun x hx=>(body x hx).1.contDiffWithinAt
  let L:=max A B
  have L0:0≤L:=A0.trans (le_max_left _ _)
  have sf(x:SpaceModel)(hx:2*R<‖x‖):
      |graphCoreLaplacian v x|≤L*((1+Real.log ‖x‖)^4*‖x‖^(-(7/2):ℝ)):=
    (src x (rt.trans_lt hx)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (pow_nonneg (by
        have hr:1≤‖x‖:=S1.trans (TS.trans (rt.trans hx.le))
        linarith only [Real.log_nonneg hr]) _) (Real.rpow_nonneg (norm_nonneg _) _)))
  refine ⟨c,first,S,R,L,S1,SR,L0,cv,fun x hx=>⟨sf x hx,fun i j=>?_⟩,?_⟩
  · exact ((body x (TS.trans_lt (rt.trans_lt hx))).2.1 i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  · exact actualGraph_outer_Newton_same_height_from_log_source v S R L R1 SR L0 4 cv first sf

#print axioms c30rTod5_the_actual_final_uncut_physical_graph_pays_its_own_flat_source_and_Newton_profile_in_the_same_original_harmonic_chart
end
end EMClassification.Tod4
