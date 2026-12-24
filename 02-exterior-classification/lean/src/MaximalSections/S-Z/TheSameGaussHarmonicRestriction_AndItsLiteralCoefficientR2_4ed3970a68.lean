import C30RTod5OneAndTheSameFinalPhysicalHarmonicSectionOwnsItsNewtonHeightAndItsLiteralOriginalOpticalEndR2
import C30RSeatSpin.OriginalPhysicalTheActualUncutGraphSuppliesItsOnlyAmbientDiracNormalValuesAndItsLiteralHarmonicHeightR4

/-! The final graph and its Newton coefficient are not selected again
when the Gauss--Spin book retains a cofinal restriction of the
original harmonic chart. The two complete written heights are equal. -/
namespace EMClassification.Tod4
open Set Filter Function Topology Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux Tod3.RestNewton
open scoped ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local notation "E" => SpaceModel

theorem c30rTod5_the_same_literal_Gauss_restriction_keeps_the_entire_final_Newton_jet_and_its_original_optical_slope_without_reselecting_the_height_or_coefficient
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(mp:0<N.sameADMMass)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q E)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(b:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e b)
    (eOld:OpenPartialHomeomorph Q E)(literal:(eOld.symm:E→Q)=(k.symm:E→Q))
    (w:Q→ℝ)(gap:∀y∈H.outside,c30rOriginalF H y<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let C:=N.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H N.twist N.a N.a0 N.m N.A.inverseChart
    let U:=actualWeakErnstU (fun x=>C.ernst ψ (Z x))
    let f:=fun x=> -C.metric (Z x) 0 0
    let Λ:=fun x=>Real.sqrt (f x/Complex.normSq (U x))
    let s:=fun x=>f x/((1-f x)*Λ x)
    let θ:=fun x=>restActualPhysicalOrbitShift C.metric (Z x)
    ContMDiff CutModel RModel ∞ w→(∀q:Q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H w q))→
    ∃ vInf S R A:ℝ,1≤S ∧ S<R ∧ 0≤A ∧
      let v:=fun x=>(N.a⁻¹)⁻¹*(N.product.symm (σ (eOld.symm x))).1-vInf
      let c:=actualRestCriticalCoefficient (restOuterFilledTail R v)
      RestActualExteriorFirstJetRate v (1/2:ℝ) ∧
      ContDiffOn ℝ ∞ v (restActualExteriorOpen S) ∧
      (∀x:E,2*R<‖x‖→
        |graphCoreLaplacian v x|≤A*((1+Real.log ‖x‖)^4*‖x‖^(-(7/2):ℝ)) ∧
        ∀i j,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) v) x|≤A*‖x‖^(-(5/2:ℝ)+1/24)) ∧
      (∀n:ℕ,∃T≥1,∃C≥0,∀x:E,T<‖x‖→
        ‖iteratedFDeriv ℝ n v x‖≤C*‖x‖^(-(1/2:ℝ)-(n:ℝ))) ∧
      (∀n:ℕ,∃T≥1,∃C≥0,∀x:E,T<‖x‖→
        ‖iteratedFDeriv ℝ n (fun y=>v y-restActualPureMonopole c y) x‖≤C*‖x‖^(-(4/3:ℝ)-(n:ℝ))) ∧
      (∀i:Ix3,actualOuterAllCartesianWeightedRates
        (fun x=>s x*(normCutSpatialPartial v x i+θ x i)) 2 actualOuterLogWeight):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ C Z ψ U f Λ s θ ws law
  obtain ⟨vInf,first,S,R,A,S1,SR,A0,cv,finite,half,newton,vWords,pWords,VWords,_⟩:=
    c30rTod5_the_same_uncut_zero_graph_has_its_true_Newton_profile_and_original_optical_lorentz_and_slope_end
      N Qe unit mp qa qb qψ k e b AF w gap ws law
  let v:=fun x:E=>w (k.symm x)-vInf
  have same:(fun x=>(N.a⁻¹)⁻¹*(N.product.symm (σ (eOld.symm x))).1-vInf)=v:=
    c30rTod2_the_literally_restricted_original_harmonic_writer_reads_the_same_final_height_used_in_both_Dirac_branches
      N unit w k eOld literal vInf
  refine ⟨vInf,S,R,A,S1,SR,A0,?_⟩
  have point (y:E):(N.a⁻¹)⁻¹*(N.product.symm (σ (eOld.symm y))).1-vInf=v y:=congrFun same y
  simp only [same,point]
  refine ⟨first,cv,?_,half,newton,VWords⟩
  intro x hx
  have upper:=finite x hx
  refine ⟨upper.1,fun i j=>?_⟩
  have rad:1≤‖x‖:=by have rr:=S1.trans_lt SR;linarith only [rr,hx]
  have read:|actualGraphAxisDerivative j (graphDir (endUnitAxis i) v) x|≤A*‖x‖^(-(5/2):ℝ):=by
    first | exact upper.2 i j | exact upper.2 j i
  exact read.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le rad (by norm_num)) A0)

#print axioms c30rTod5_the_same_literal_Gauss_restriction_keeps_the_entire_final_Newton_jet_and_its_original_optical_slope_without_reselecting_the_height_or_coefficient
end
end EMClassification.Tod4
