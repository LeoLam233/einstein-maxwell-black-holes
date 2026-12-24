import C30RTod5TheSameFinalOriginalHarmonicHeightPaysItsTrueFlatSourceAndItsOwnNewtonAsymptoticR2
import C30RTod5TheSameNewtonMonopoleHasARealFasterPointwiseRemainderBeforeTheUniformJetInterpolationR2
import C30RTod5TheSameChosenUncutHarmonicHeightPaysItsTrueAnnularJetsAtEveryOrderAfterItsOwnLimitIsSubtracted
import C30RTod5TheSameWeakHarmonicRoofAndItsActualNewtonPolePayBothUnscaledAllOrderRatesByOnePhysicalAnnulusR3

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

theorem c30rTod5_the_same_actual_final_uncut_harmonic_graph_retains_its_original_Newton_coefficient_and_both_all_order_rates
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
        let c:=actualRestCriticalCoefficient (restOuterFilledTail R v)
        (∀n:ℕ,∃T≥1,∃C≥0,∀x:SpaceModel,T<‖x‖→
          ‖iteratedFDeriv ℝ n v x‖≤C*‖x‖^(-(1/2:ℝ)-(n:ℝ))) ∧
        (∀n:ℕ,∃T≥1,∃C≥0,∀x:SpaceModel,T<‖x‖→
          ‖iteratedFDeriv ℝ n (fun y=>v y-restActualPureMonopole c y) x‖≤C*‖x‖^(-(4/3:ℝ)-(n:ℝ))) :=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro us law
  obtain ⟨vInf,first,S,R,A,S1,SR,A0,cv,physical,_⟩:=
    c30rTod5_the_actual_final_uncut_physical_graph_pays_its_own_flat_source_and_Newton_profile_in_the_same_original_harmonic_chart
      N Qe unit mp qa qb qψ k e b AF u gap us law
  let v:=fun x=>u (k.symm x)-vInf
  let c:=actualRestCriticalCoefficient (restOuterFilledTail R v)
  obtain ⟨B',B'0,strong⟩:=
    c30rTod5_the_same_outer_Newton_coefficient_has_a_strictly_faster_zeroth_remainder_for_the_true_annular_interpolation
      v S R A (S1.trans SR.le) SR A0 cv first (fun x hx=>(physical x hx).1)
  obtain ⟨T,T1,B,B1,r,rp,rR,actual⟩:=
    c30rTod5_the_same_final_original_harmonic_height_at_its_actual_limit_keeps_all_local_physical_annular_jets
      N Qe unit mp qa qb qψ k e b AF u gap us law vInf first
  have firstCopy:=first
  obtain ⟨Rf,C,C0,zeroth,_⟩:=firstCopy
  let G:=max (2*R) (max S Rf)
  have GS:S≤G:=(le_max_left _ _).trans (le_max_right _ _)
  have GRf:Rf≤G:=(le_max_right _ _).trans (le_max_right _ _)
  have GR:2*R≤G:=le_max_left _ _
  have vg:ContDiffOn ℝ ∞ v (restActualExteriorOpen G):=
    cv.mono (fun x hx=>GS.trans_lt hx)
  have all:=
    c30rTod5_the_same_physical_harmonic_height_and_its_exact_Newton_pole_pay_both_true_all_order_cartesian_rates
      v c G T B r C B' T1 B1 rp rR C0 B'0 vg
      (fun x hx=>zeroth x (GRf.trans_lt hx))
      (fun x hx=>strong x (GR.trans_lt hx)) actual
  exact ⟨vInf,first,S,R,A,S1,SR,A0,cv,physical,all⟩

#print axioms c30rTod5_the_same_actual_final_uncut_harmonic_graph_retains_its_original_Newton_coefficient_and_both_all_order_rates
end
end EMClassification.Tod4
