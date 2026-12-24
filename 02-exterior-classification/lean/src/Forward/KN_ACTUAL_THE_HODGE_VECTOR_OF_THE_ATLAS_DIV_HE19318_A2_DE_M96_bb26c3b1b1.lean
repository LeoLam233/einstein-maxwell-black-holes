import integration_tod3.RestActualNativeSectionKomarBook
import integration_tod3.RestActualPhysicalVectorDivergenceProduction
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 SpinClifford RestHarmonic SwitchedFlux
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M Y:Type*} [TopologicalSpace M] [TopologicalSpace Y] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  {A:ActualSpatialMetricAtlas Y} {D:Set M}

def knActualHodgeVectorOfTheRealSectionRestriction (L:RestActualNativeSection A D) (o:RestActualSpatialClosedOrientedTwo A)
    (B:MetricField M) (p:Y) (y:SpaceModel):SpaceModel:=WithLp.toLp 2
  (fun i=>o.sign p y*restActualSpatialCyclicDensity (L.nativeForm B p y) i/actualHorizontalChartDensity (A.metric p) y)

theorem kn_actual_the_same_restricted_real_spacetime_two_form_gives_a_global_density_vector_with_its_own_true_divergence_on_any_original_marked_metric_atlas_even_if_the_form_is_not_closed
    (L:RestActualNativeSection A D) (o:RestActualSpatialClosedOrientedTwo A) (B:MetricField M)
    (sm:∀p i j,ContDiffOn ℝ ∞ (fun z=>L.nativeForm B p z i j) (A.chart p).target)
    (alt:∀p∈D,∀u v:TVec p,B p u v= -B p v u)
    (overlapRegular:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y):
    let V:=knActualHodgeVectorOfTheRealSectionRestriction L o B
    ∃W:RestActualSpatialDivergenceField A,W.vector=V ∧
      ∀p,W.divergence p=restActualWrittenVectorDivergence A V p (A.chart p p):=by
  intro V
  have smooth(p:Y):ContDiffOn ℝ ∞ (V p) (A.chart p).target:=by
    let e:=A.chart p
    have S:ContDiffOn ℝ ∞ (o.sign p) e.target:=fun y hy=>(contDiffAt_const.congr_of_eventuallyEq (o.signLocal p y hy)).contDiffWithinAt
    have den:ContDiffOn ℝ ∞ (actualHorizontalChartDensity (A.metric p)) e.target:=(actualMatrix_det_contDiffOn _ _ (A.metricSmooth p)).sqrt (fun y hy=>(A.metricPositive p y hy).ne')
    have cv(i:Ix3):ContDiffOn ℝ ∞ (fun y=>(V p y) i) e.target:=(S.mul (sm p (actualSpatialNext i) (actualSpatialPrev i))).div den (fun y hy=>(Real.sqrt_pos.mpr (A.metricPositive p y hy)).ne')
    rw [show V p=(fun y=>∑i:Ix3,(V p y) i • endUnitAxis i) from funext (fun y=>(sum_smul_endUnitAxis (V p y)).symm)]
    exact ContDiffOn.sum (fun i _=>(cv i).smul contDiffOn_const)
  have transfer(p q x:Y) (hx:x∈(A.chart p).source∩(A.chart q).source):
      fderiv ℝ (A.transition p q) (A.chart p x) (V p (A.chart p x))=V q (A.chart q x):=by
    let y:=A.chart p x
    let z:=A.chart q x
    let J:=actualSpatialJacobian (A.transition p q) y
    let hp:=A.metric p y
    let hq:=A.metric q z
    have ys:y∈(A.chart p).target:=(A.chart p).map_source hx.1
    have zs:z∈(A.chart q).target:=(A.chart q).map_source hx.2
    have H:hp=J.transpose*hq*J:=by
      have T:=A.metricTransition p q x hx
      change hp=J.transpose*A.metric q (A.transition p q y)*J at T
      rwa [A.transition_reads hx.1] at T
    have J0:IsUnit J.det:=by
      apply isUnit_iff_ne_zero.mpr
      intro no
      have T:=congrArg Matrix.det H
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,no,zero_mul,zero_mul] at T
      exact (A.metricPositive p y ys).ne' T
    have sk(i j:Ix3):L.nativeForm B q z i j= -L.nativeForm B q z j i:=
      alt _ (L.image (mem_univ _)) _ _
    have R:=rest_actual_oriented_spatial_cyclic_true_vector_coordinates hq (L.nativeForm B q z) J
      (o.sign p y) (o.sign q z) (A.metricPositive q z zs) J0 (o.signChange p q x hx) sk
    have push:J.mulVec (fun i=>V p y i)=fun i=>V q z i:=by
      change J.mulVec (fun i=>o.sign p y*restActualSpatialCyclicDensity (L.nativeForm B p y) i/Real.sqrt hp.det)=
        fun i=>o.sign q z*restActualSpatialCyclicDensity (L.nativeForm B q z) i/Real.sqrt hq.det
      rw [H,L.form_overlap B p q x hx]
      exact R
    ext i
    have K:=congrFun (actual_spatial_transfer_vector (fderiv ℝ (A.transition p q) y) (V p y)) i
    exact K.symm.trans (congrFun push i)
  exact ⟨restActualDivergenceField_of_physical_vector V smooth transfer overlapRegular sym,rfl,fun _=>rfl⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_restricted_real_spacetime_two_form_gives_a_global_density_vector_with_its_own_true_divergence_on_any_original_marked_metric_atlas_even_if_the_form_is_not_closed
