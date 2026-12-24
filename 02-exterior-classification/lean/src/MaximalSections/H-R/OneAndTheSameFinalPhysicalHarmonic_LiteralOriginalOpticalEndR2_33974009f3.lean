import C30RTod5TheSameFinalOriginalHarmonicSectionPaysItsHalfOrderJetsAndItsOwnFullNewtonRemainderAtEveryOrder
import C30RTod5TheOriginalPhysicalOpticalFactorOfTheSameHarmonicRoofHasItsAllOrderInverseRadiusCorrection
import C30RTod5TheSameFullNewtonHeightPaysItsTwoIntegerGradedOrdersInEveryOriginalCartesianSlopeSlot
import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_WEIGHTED_CONSTANT_AND_POWER_TRADE_R4
import C30RTod5TheOriginalHarmonicADMTailPaysTheFourPhysicalRawCoefficientSlotsAndAUniformPositiveOpticalRadiusR3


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

theorem c30rTod5_the_same_uncut_zero_graph_has_its_true_Newton_profile_and_original_optical_lorentz_and_slope_end
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(mp:0<N.sameADMMass)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q SpaceModel)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(b:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e b)
    (u:Q→ℝ)(gap:∀y∈H.outside,c30rOriginalF H y<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let C:=N.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H N.twist N.a N.a0 N.m N.A.inverseChart
    let U:=actualWeakErnstU (fun x=>C.ernst ψ (Z x))
    let f:=fun x=> -C.metric (Z x) 0 0
    let d:=fun x=>Complex.normSq (U x)
    let Λ:=fun x=>Real.sqrt (f x/d x)
    let σ:=fun x=>f x/((1-f x)*Λ x)
    let γ:=fun x=>restActualPhysicalOrbitMetric C.metric (Z x)
    let θ:=fun x=>restActualPhysicalOrbitShift C.metric (Z x)
    ContMDiff CutModel RModel ∞ u→(∀q:Q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H u q))→
    ∃ vInf:ℝ,let v:=fun x=>u (k.symm x)-vInf
      let p:=fun x i=>normCutSpatialPartial v x i
      let V:=fun x i=>σ x*(p x i+θ x i)
      let w:=c30rTod5LiteralPhysicalOpticalFactorCorrection γ Λ σ θ p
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
          ‖iteratedFDeriv ℝ n (fun y=>v y-restActualPureMonopole c y) x‖≤C*‖x‖^(-(4/3:ℝ)-(n:ℝ))) ∧
        actualOuterAllCartesianWeightedRates v 1 actualOuterPureWeight ∧
        (∀i:Ix3,actualOuterAllCartesianWeightedRates (fun x=>p x i) 2 actualOuterPureWeight) ∧
        (∀i:Ix3,actualOuterAllCartesianWeightedRates (fun x=>V x i) 2 actualOuterLogWeight) ∧
        ∃ T≥1,ContDiffOn ℝ ∞ w (restActualExteriorOpen T) ∧
          (∀x:SpaceModel,T<‖x‖→0<1-actualOuterNativePressureNormSquare (γ x) (Λ x) (σ x) (θ x) (p x)) ∧
          ∀n:ℕ,∃C≥0,∀x:SpaceModel,T<‖x‖→
            ‖iteratedFDeriv ℝ n w x‖≤C*‖x‖^(-(1:ℝ)-(n:ℝ)):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro C Z ψ U f d Λ σ γ θ us law
  obtain ⟨vInf,first,S,R,A,S1,SR,A0,cv,finite,half,newton⟩:=
    c30rTod5_the_same_actual_final_uncut_harmonic_graph_retains_its_original_Newton_coefficient_and_both_all_order_rates
      N Qe unit mp qa qb qψ k e b AF u gap us law
  let v:=fun x=>u (k.symm x)-vInf
  let p:=fun x i=>normCutSpatialPartial v x i
  let c:=actualRestCriticalCoefficient (restOuterFilledTail R v)
  let a:=fun x=>γ x 0 0/(Λ x)^2
  obtain ⟨vh,ph⟩:=c30rTod5_the_same_Newton_height_uses_its_original_full_graded_cartesian_height_and_each_slope_order
    v c S S1 cv newton
  have pd(i:Ix3):(fun x=>p x i)=graphDir (endUnitAxis i) v:=rfl
  have pS(i:Ix3):ContDiffOn ℝ ∞ (fun x=>p x i) (restActualExteriorOpen S):=by
    change ContDiffOn ℝ ∞ (actualGraphIteratedAxisDerivative [i] v) (restActualExteriorOpen S)
    exact actualGraph_same_smooth_height_words_regular _ (rest_actual_exterior_isOpen S) v cv [i]
  obtain ⟨J,J1,κ,kp,gg,aa,ss,tt,hj⟩:=
    c30rTod5_the_same_unscaled_adm_fields_pay_their_true_four_weighted_annular_coefficients_and_positive_floors N mp
  let B:=max S J
  let E:=restActualExteriorOpen B
  have sj:E⊆restActualExteriorOpen J:=by
    intro x hx
    change B<‖x‖ at hx
    change J<‖x‖
    exact (le_max_right S J).trans_lt hx
  have sS:E⊆restActualExteriorOpen S:=by
    intro x hx
    change B<‖x‖ at hx
    change S<‖x‖
    exact (le_max_left S J).trans_lt hx
  have ps(i:Ix3):ContDiffOn ℝ ∞ (fun x=>p x i) E ∧
      actualOuterAllCartesianWeightedRates (fun x=>p x i) 2 actualOuterPureWeight:=
    ⟨(pS i).mono sS,(pd i).symm ▸ ph i⟩
  have sharpV(i:Ix3):actualOuterAllCartesianWeightedRates (fun x=>σ x*(p x i+θ x i)) 2 actualOuterLogWeight:=by
    have theta:ContDiffOn ℝ ∞ (fun x=>θ x i) E:=(tt i).1.mono sj
    have both:actualOuterAllCartesianWeightedRates (fun x=>p x i+θ x i) 2 actualOuterLogWeight:=
      actualOuter_same_weighted_word_rate_add_on_end B (fun x=>p x i) (fun x=>θ x i) 2
        actualOuterLogWeight (ps i).1 theta
        (actualOuter_same_pure_weight_can_pay_log_at_same_order _ 2 (ps i).2) (tt i).2
    exact actualOuter_same_pure_log_word_rates_multiply B σ _ 0 2 (ss.1.mono sj)
      ((ps i).1.add theta) ss.2 both
  have floors(x:SpaceModel)(hx:B<‖x‖):=(hj x (sj hx))
  have woll:=
    c30rTod5_the_same_actual_harmonic_graph_and_original_optical_coefficients_pay_their_full_Lorentz_factor_remainder
      γ Λ σ θ p B κ kp (fun i j=>⟨(gg i j).1.mono sj,(gg i j).2⟩) (aa.1.mono sj) aa.2
      (ss.1.mono sj) ss.2 (fun i=>⟨(tt i).1.mono sj,(tt i).2⟩) ps (fun x hx=>
        ⟨(floors x hx).2.1,(floors x hx).2.2.1,(floors x hx).2.2.2.2.2.2.2.1,(floors x hx).2.2.2.2.2.2.2.2⟩)
  exact ⟨vInf,first,S,R,A,S1,SR,A0,cv,finite,half,newton,vh,fun i=>(ps i).2,sharpV,woll⟩

#print axioms c30rTod5_the_same_uncut_zero_graph_has_its_true_Newton_profile_and_original_optical_lorentz_and_slope_end
end
end EMClassification.Tod4
