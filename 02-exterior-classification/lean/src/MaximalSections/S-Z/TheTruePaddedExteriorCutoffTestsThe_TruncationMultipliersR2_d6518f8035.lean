import C30RTod5TheActualSolvedPhysicalDoubleTestsItsOwnMaximalHeightAgainstEverySmoothGlobalScalarInItsUnchangedVolumeR2
import TOD4_GRAPH_ACTUAL_OUTER_SMOOTH_PADDED_TRUNCATION_TEST_R4

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.RestHarmonic Tod3.StationaryTransform Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [T2Space B] [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

/-- Test the same solved graph with its true exterior cutoff and a
smooth signed height truncation. The cutoff has derivative only in a
fixed collar where the same height is bounded, so it cannot introduce
any extra flux. No actual graph regularity of the limiting sharp
truncation or final cut is used in the smooth tests. -/
theorem c30rTod5_the_actual_filled_height_and_its_own_padded_outer_cutoff_supply_all_true_smooth_signed_test_fluxes
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (D : ActualFillingNativeADMAtlas A) (s : ℝ) (u ζ : B→ℝ) (B₀:ℝ)
    (U : ContMDiff CutModel RModel ∞ u) (C : ContMDiff CutModel RModel ∞ ζ)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (P : D.pressureAdmissible s u) (Z : actualFillingCompactADMPhysicalResidual A D s u=0)
    (pad : ∀ x:B, |u x|≤B₀ ∨
      fderiv ℝ (ζ∘(A.chart x).symm) (A.chart x x)=0)
    (bounds:∀x,ζ x∈Icc (0:ℝ) 1):
    ∃ F:B→ℝ, Integrable F A.volume ∧
      (∀ p x,x∈(A.chart p).source→
        let y:=(A.chart p) x
        let z:=actualFillingNativeADMRead p y
        let G:=D.metricAt s p
        let a:=actualFillingNativeGraphSlope A u p
        F x=ζ x*((∑ i:Ix3,chartDirectional (endUnitAxis i) (u∘(A.chart p).symm) y*
          stationaryGraphSpatialFlux G a z i)/actualHorizontalChartDensity (A.metric p) y)) ∧
      ∀ ε>0,(∫ x,actualOuterSmoothTruncationMultiplier B₀ ε (u x)*F x ∂A.volume)=0:=by
  obtain ⟨P₀,Pi,_,read⟩:=
    c30rTod5_the_actual_solved_filled_maximal_graph_has_the_genuine_global_weak_test_in_its_same_original_physical_volume
      A D s u u U U he P Z
  let F:=fun x=>ζ x*P₀ x
  have Fi:Integrable F A.volume:=(Pi.norm).mono'
    (C.continuous.aestronglyMeasurable.mul Pi.aestronglyMeasurable)
    (Eventually.of_forall (fun x=>by
      change ‖ζ x*P₀ x‖≤‖P₀ x‖
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (bounds x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (bounds x).2))
  refine ⟨F,Fi,fun p x X=>congrArg (fun q=>ζ x*q) (read p x X),?_⟩
  intro ε ep
  let T:=actualOuterSmoothTruncationTest B₀ ε
  let V:=actualOuterSmoothTruncationMultiplier B₀ ε
  let χ:=fun x=>ζ x*T (u x)
  have TC:ContDiff ℝ ∞ T:=(actualOuter_same_smooth_truncation_test_derivative B₀ ε).1
  have χC:ContMDiff CutModel RModel ∞ χ:=
    C.mul (((contMDiff_iff_contDiff).mpr TC).comp U)
  obtain ⟨S,_,Sz,Sread⟩:=
    c30rTod5_the_actual_solved_filled_maximal_graph_has_the_genuine_global_weak_test_in_its_same_original_physical_volume
      A D s u χ U χC he P Z
  have eq(x:B):S x=V (u x)*F x:=by
    let e:=A.chart x
    let y:=e x
    let v:=u∘e.symm
    let w:=ζ∘e.symm
    have yT:y∈e.target:=e.map_source (A.memSource x)
    have vv:v y=u x:=congrArg u (e.left_inv (A.memSource x))
    have ww:w y=ζ x:=congrArg ζ (e.left_inv (A.memSource x))
    have vd:DifferentiableAt ℝ v y:=((contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he x))).contDiffAt
      (e.open_target.mem_nhds yT)).differentiableAt (by simp)
    have wd:DifferentiableAt ℝ w y:=((contMDiffOn_iff_contDiffOn.mp (C.comp_contMDiffOn (he x))).contDiffAt
      (e.open_target.mem_nhds yT)).differentiableAt (by simp)
    have td:HasDerivAt T (V (v y)) (v y):=(actualOuter_same_smooth_truncation_test_derivative B₀ ε).2 _
    have d:∀ a:SpaceModel, fderiv ℝ (χ∘e.symm) y a=
        (ζ x*V (u x))*fderiv ℝ v y a:=by
      intro a
      have q:χ∘e.symm=w*(T∘v):=rfl
      rw [q,((wd.hasFDerivAt).mul (td.hasFDerivAt.comp y vd.hasFDerivAt)).fderiv]
      change w y*(fderiv ℝ v y a*V (v y))+T (v y)*fderiv ℝ w y a=_
      rw [vv,ww]
      have zero:T (u x)*fderiv ℝ w y a=0:=by
        rcases pad x with E|E
        · rw [show T (u x)=0 from actualOuter_same_smooth_truncation_test_zero_on_padded_collar B₀ ε _ ep E,zero_mul]
        · have z:fderiv ℝ w y=0:=E
          rw [z]
          simp
      rw [zero,add_zero]
      ring
    rw [Sread x x (A.memSource x)]
    unfold F
    rw [read x x (A.memSource x)]
    change (∑ i:Ix3,fderiv ℝ (χ∘e.symm) y (endUnitAxis i) * _) / _=
      V (u x)*(ζ x*((∑ i:Ix3,fderiv ℝ v y (endUnitAxis i)*_)/_))
    simp only [d,mul_assoc,←Finset.mul_sum]
    ring
  rw [show (fun x=>actualOuterSmoothTruncationMultiplier B₀ ε (u x)*F x)=S from funext (fun x=>(eq x).symm)]
  exact Sz

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_filled_height_and_its_own_padded_outer_cutoff_supply_all_true_smooth_signed_test_fluxes
