import C30RTod5OnePhysicalMeasuredAngularAtlasMakesItsFiniteActualL2PartitionAndBothNativeMapsInTheSameSquaresR2
import C30RTod5OneActualAngularMetricAreaChartWithItsExactAffineSquarePaysBothLiteralOriginalHilbertReturnsR5

namespace EMClassification.Tod4
open Set Function Filter MeasureTheory Topology
open scoped ENNReal Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "ν" => actualNHScreenSquareMeasure 0 0

variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

theorem c30rTod5_the_actual_trial_square_reads_the_original_measured_area_through_its_own_chart_and_density
    (B:ActualOriginalAngleMetricAtlas Y)(μ:Measure Y)
    (i:Y)(S:C30RTod5MeasuredTrialSquare B μ i)
    (actual:∀ j,μ.restrict (B.chart j).source=(B.localMeasure j).restrict (B.chart j).source)
    (positive:∀z∈(B.chart i).target,0<B.realDensity i z) :
    let val:=fun z:Ω=>c30rTod5WriteSameProductAngle
      (c30rTod5ReadSameProductAngle (B.chart i i)+S.scale • (z-((1/2:ℝ),(1/2:ℝ))))
    (∀z∈S.e.target, (B.chart i) (S.e.symm z)=val z ∧ val z∈(B.chart i).target) ∧
    ContinuousOn S.density S.e.target ∧ (∀z∈S.e.target,0<S.density z) ∧
    Measure.map S.q (μ.restrict S.e.source)=
      (((volume:Measure ℝ).prod volume).withDensity (fun z=>ENNReal.ofReal (S.density z))).restrict S.e.target := by
  classical
  intro val
  have wr(z:Ω)(h:z∈S.e.target):(B.chart i) (S.e.symm z)=val z:=by
    have he:=S.affine (S.e.symm z) (S.e.map_target h)
    rw [S.e.right_inv h] at he
    exact he
  have vt(z:Ω)(h:z∈S.e.target):val z∈(B.chart i).target:=by
    rw [←wr z h]
    exact (B.chart i).map_source (S.source ▸ S.e.map_target h)
  have valC:Continuous val:=c30rTod5WriteSameProductAngle.continuous.comp
    (continuous_const.add ((continuous_id.sub continuous_const).const_smul S.scale))
  have ds:S.density=fun z=>S.scale^2*B.realDensity i (val z):=funext S.densityRead
  refine ⟨fun z h=>⟨wr z h,vt z h⟩,?_,?_,?_⟩
  · rw [ds]
    exact continuousOn_const.mul ((B.densityContinuous i).comp valC.continuousOn (fun z hz=>vt z hz))
  · intro z Z
    rw [ds]
    exact mul_pos (sq_pos_of_pos S.scalePos) (positive _ (vt z Z))
  · obtain ⟨q,back,V,ρ,L,R,qm,bm,vm,ve,qr,br,dr,dc,dp,qp,bp,lr,rr,dict⟩:=
      c30rTod5_one_measured_angular_chart_and_its_literal_affine_square_pay_both_original_L2_readers_and_its_true_full_density
        B μ actual i S.e S.scale S.scalePos S.source S.box S.affine positive
    have eq:q=ᵐ[μ.restrict S.e.source] S.q :=
      (ae_restrict_mem S.e.open_source.measurableSet).mono
        (fun y Y=>(qr y Y).trans (S.qRead y Y).symm)
    have de:ρ=S.density:=funext (fun z=>(dr z).trans (S.densityRead z).symm)
    rw [←Measure.map_congr eq,dict,de]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_trial_square_reads_the_original_measured_area_through_its_own_chart_and_density