import C30RTod5AllActualPointsOfTheSameChargedMeasuredHorizonHaveRetainedExactSmoothUniformlyEllipticAdjointRoomsR2
import C30RTod5TheOriginalMeasuredScreenWeakIdentityProducesOneGlobalSmoothPhysicalDensityR5
import C30RTod5TheSameActualChartTurnsEachCompactAdjointDensityTestIntoTheNegativeOfItsOneOriginalAngularCurrentPairingR4
import Mathlib.MeasureTheory.Measure.OpenPos

namespace EMClassification.Tod4
open C30RSeatEnds ClassificationInput WedgeEdge Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

/-- The true compact open-support area identifies the smooth regularity
representative with the stated continuous density at every original
angle, not just almost everywhere. -/
theorem c30rTod5_the_same_original_continuous_density_is_smooth_once_it_has_all_true_angular_adjoint_tests
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (u:Y→ℝ)(uc:Continuous u)
    (R:(i:Y)→(z:E₂)→z∈(B.B.chart i).target→C30RTod5ActualChargedAdjointRoom A B i z)
    (weak:∀i z (Z:z∈(B.B.chart i).target) (p:E₂→ℝ),ContDiff ℝ ∞ p→HasCompactSupport p→
        tsupport p⊆(R i z Z).O→
        (∫x,u x*(c30rTod5ActualCompactAngularAreaTest B.B i
          (c30rTod5EuclideanAngularWeakOperator (R i z Z).a (R i z Z).b p)) x ∂B.μ)=0):
    ContMDiff I₂ I₁ ∞ u := by
  classical
  let μ:=B.μ
  letI:IsFiniteMeasure μ:=B.finite
  letI:μ.IsOpenPosMeasure:=B.openPositive
  let e:=B.B.chart
  let δ(i:Y)(z:E₂)(Z:z∈(e i).target):0<B.B.realDensity i z:=(B.density i z Z).2
  let v:C(Y,ℝ):=⟨u,uc⟩
  have u₂:MemLp u 2 μ:=(memLp_congr_ae (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ v)).mp (Lp.memLp (ContinuousMap.toLp 2 μ ℝ v))
  let qR(i:Y):=R i (e i i) ((e i).map_source (B.B.centered i))
  have init(i:Y)(V:Opens E₂)(VO:(V:Set E₂)⊆(qR i).O)
      (p:E₂→ℝ)(ps:ContDiff ℝ ∞ p)(pc:HasCompactSupport p)(pt:tsupport p⊆V) :
      (∫ x in (e i).source∩(e i)⁻¹' (V:Set E₂),
        u x*(c30rTod5EuclideanAngularWeakOperator (qR i).a (qR i).b p (e i x)/B.B.realDensity i (e i x)) ∂μ)=0:=by
    let Q:=c30rTod5EuclideanAngularWeakOperator (qR i).a (qR i).b p
    let q:=c30rTod5ActualCompactAngularAreaTest B.B i Q
    have w:(∫x,u x*q x ∂μ)=0:=weak i (e i i) ((e i).map_source (B.B.centered i)) p ps pc (pt.trans VO)
    have supp:tsupport Q⊆tsupport p:=
      (c30rTod5_the_whole_adjoint_angular_test_is_smooth_and_has_no_support_beyond_its_true_compact_test
        (qR i).a (qR i).b (qR i).aS (qR i).bS _ ps).2
    let U:=(e i).source∩(e i)⁻¹'(V:Set E₂)
    have Uo:IsOpen U:=(e i).continuousOn.isOpen_inter_preimage (e i).open_source V.isOpen
    rw [←integral_indicator Uo.measurableSet]
    convert w using 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change U.indicator (fun x=>u x*(Q (e i x)/B.B.realDensity i (e i x))) y=u y*q y
    by_cases Y:y∈(e i).source
    · have qt:q y=Q (e i y)/B.B.realDensity i (e i y):=indicator_of_mem Y _
      rw [qt]
      by_cases B':e i y∈V
      · exact indicator_of_mem (show y∈U from ⟨Y,B'⟩) _
      · rw [indicator_of_notMem (show y∉U from fun h=>B' h.2)]
        have dz:Q (e i y)=0:=image_eq_zero_of_notMem_tsupport (fun h=>B' (pt (supp h)))
        rw [dz,zero_div,mul_zero]
    · rw [indicator_of_notMem (show y∉U from fun h=>Y h.1),show q y=0 from indicator_of_notMem Y _,mul_zero]
  obtain ⟨f,fs,fv,_,_,_⟩:=c30rTod5_one_measured_density_with_its_native_weak_angular_tests_has_one_smooth_physical_representative
    B.B μ B.area δ B.forward u uc.measurable u₂
    (fun i=>(qR i).O) (fun i=>(qR i).contains) (fun i=>(qR i).actual)
    (fun i=>(qR i).a) (fun i=>(qR i).b) (fun i=>(qR i).aS) (fun i=>(qR i).bS)
    (fun i z h k l=>(qR i).sym z h k l)
    (fun i=>(qR i).c) (fun i=>(qR i).pc) (fun i=>(qR i).cOne) (fun i=>(qR i).ell) init
  have eq:EqOn f u univ:=Measure.eqOn_open_of_ae_eq (by simpa only [Measure.restrict_univ] using fv)
    isOpen_univ fs.continuous.continuousOn uc.continuousOn
  have final:f=u:=funext (fun x=>eq (mem_univ x))
  rw [←final]
  exact fs

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_continuous_density_is_smooth_once_it_has_all_true_angular_adjoint_tests