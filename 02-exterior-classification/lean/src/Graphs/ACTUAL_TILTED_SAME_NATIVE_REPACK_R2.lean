import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_SAME_GERM_HIGHER_CLUSTER
import TOD4_GRAPH_ACTUAL_TILTED_MAXIMAL_ZERO_LAPSE_SAME_PATCH
import integration_tod3.StationaryActualTimeChartBasis

/-! The zero-lapse analysis and the short original orbit use
the same written fields. The conversion is the already fixed
actual continuous linear equivalence of the tilted chart. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.StationaryRicci Tod3.ChartCovariance
open scoped ContDiff Topology BigOperators
noncomputable section

def actualGraphTiltedRepackImmersion (w : SpaceModel→ℝ) : SpaceModel→SpaceTimeModel :=
  fun y=>actualAxisRepack.symm (w y,y)

def actualGraphTiltedRepackPair (G : Cov2) (w : SpaceModel→ℝ) :
    SpaceModel→ActualTiltedPhysicalPair :=
  fun y=>
    let L := actualAxisRepack.symm.toContinuousLinearMap
    (((ContinuousLinearMap.compL ℝ (ℝ×SpaceModel) SpaceTimeModel ℝ).flip L).comp
      ((chartB G (actualGraphTiltedRepackImmersion w y)).comp L))

def actualGraphTiltedRepackDirection (T : SpaceTimeModel→SpaceTimeModel) :
    (ℝ×SpaceModel)→(ℝ×SpaceModel) :=
  fun z=>actualAxisRepack (T (actualAxisRepack.symm z))

theorem actualGraph_same_tilted_repack_immersion_true_differential
    (w : SpaceModel→ℝ) (y a : SpaceModel) (D : DifferentiableAt ℝ w y) :
    fderiv ℝ (actualGraphTiltedRepackImmersion w) y a=
      actualAxisRepack.symm (fderiv ℝ w y a,a) := by
  let L := (fderiv ℝ w y).prod (ContinuousLinearMap.id ℝ SpaceModel)
  have J : HasFDerivAt (fun z=>(w z,z)) L y := D.hasFDerivAt.prodMk (hasFDerivAt_id y)
  have K : HasFDerivAt (actualGraphTiltedRepackImmersion w)
      (actualAxisRepack.symm.toContinuousLinearMap.comp L) y :=
    actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp y J
  rw [K.fderiv]; rfl

theorem actualGraph_same_tilted_repack_signed_lapse
    (G : Cov2) (w : SpaceModel→ℝ) (n : SpaceModel→SpaceTimeModel)
    (T : SpaceTimeModel→SpaceTimeModel) (y : SpaceModel) :
    -actualGraphTiltedRepackPair G w y (actualAxisRepack (n y))
        (actualGraphTiltedRepackDirection T (w y,y))=
      -chartB G (actualGraphTiltedRepackImmersion w y) (n y)
        (T (actualGraphTiltedRepackImmersion w y)) := by
  change -chartB G (actualGraphTiltedRepackImmersion w y)
    (actualAxisRepack.symm (actualAxisRepack (n y)))
    (actualAxisRepack.symm (actualAxisRepack (T (actualAxisRepack.symm (w y,y)))))=_
  simp only [
    ContinuousLinearEquiv.symm_apply_apply,actualGraphTiltedRepackImmersion]

theorem actualGraph_same_tilted_repack_original_hypersurface_normal
    (G : Cov2) (w : SpaceModel→ℝ) (n : SpaceModel→SpaceTimeModel)
    (y : SpaceModel) (D : DifferentiableAt ℝ w y)
    (normal : ∀ a,chartB G (actualGraphTiltedRepackImmersion w y) (n y)
      (fderiv ℝ (actualGraphTiltedRepackImmersion w) y a)=0) :
    ∀ a,actualGraphTiltedRepackPair G w y (actualAxisRepack (n y)) (fderiv ℝ w y a,a)=0 := by
  intro a
  have N := normal a
  rw [actualGraph_same_tilted_repack_immersion_true_differential w y a D] at N
  change chartB G (actualGraphTiltedRepackImmersion w y)
    (actualAxisRepack.symm (actualAxisRepack (n y))) (actualAxisRepack.symm (fderiv ℝ w y a,a))=0
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using N

theorem actualGraph_same_tilted_repack_original_orbit_derivative
    (p : ℝ→SpaceTimeModel) (T : SpaceTimeModel→SpaceTimeModel) (s : ℝ)
    (D : HasDerivAt p (T (p s)) s) :
    HasDerivAt (fun t=>actualAxisRepack (p t))
      (actualGraphTiltedRepackDirection T (actualAxisRepack (p s))) s := by
  unfold actualGraphTiltedRepackDirection
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact actualAxisRepack.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s D

theorem actualGraph_same_tilted_repack_original_tall_time_axis
    (G : Cov2) (w : SpaceModel→ℝ) (n : SpaceModel→SpaceTimeModel) (y : SpaceModel) :
    actualGraphTiltedRepackPair G w y (actualAxisRepack (n y)) (1,0)=
      chartB G (actualGraphTiltedRepackImmersion w y) (n y) (eAxis 0) := by
  change chartB G (actualGraphTiltedRepackImmersion w y)
    (actualAxisRepack.symm (actualAxisRepack (n y))) (actualAxisRepack.symm (1,0))=_
  rw [ContinuousLinearEquiv.symm_apply_apply,←actual_axisRepack_axis0,
    ContinuousLinearEquiv.symm_apply_apply]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_tilted_repack_immersion_true_differential
#print axioms EMClassification.Tod4.actualGraph_same_tilted_repack_signed_lapse
#print axioms EMClassification.Tod4.actualGraph_same_tilted_repack_original_hypersurface_normal
#print axioms EMClassification.Tod4.actualGraph_same_tilted_repack_original_orbit_derivative
#print axioms EMClassification.Tod4.actualGraph_same_tilted_repack_original_tall_time_axis
