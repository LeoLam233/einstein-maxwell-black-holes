import C30RTod5TheAlreadyChosenUnitHarmonicChartReadsItsOwnCanonicalErnstPotentialAndPhysicalFourMetricR2
import C30RTod5TheRealSharpRankPreservesTheOriginalStationaryColumnRatiosAndItsOwnFasterHarmonicInverseShiftR2

namespace EMClassification.Tod4
open Set Function Matrix C30RSeatEnds
open Tod3.Recovery Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
 [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Once the true time column of the same writer is the physical
Killing field, the physical Ernst change has the original rank
shape before any normalization of the Cartesian lengths. -/
theorem c30rTod5_the_same_native_original_killing_axis_reads_its_actual_canonical_rank_and_no_independent_mixed_columns
    (H : ClassificationInput (M:=M) (S:=S)) (Q : ActualNormalizedErnstPotentials H)
    (p:M) (L:SpaceTimeModel→L[ℝ]TVec p) (time:L (eAxis 0)=H.T p) (s:ℝ):
    let g:Matrix Ix4 Ix4 ℝ:=fun i j=>H.g p (L (eAxis i)) (L (eAxis j))
    horizontalSharpMetric g stationTime ((1-s)/(1+s)) (c30rSharpFactor Q s p)=
      fun i j=>c30rGlobalSharpTensor Q s p (L (eAxis i)) (L (eAxis j)):=by
  intro g
  let ξ:=fun i:Ix4=>H.g p (H.T p) (L (eAxis i))
  have col (i:Ix4) : (g *ᵥ stationTime) i=ξ i := by
    rw [show (g *ᵥ stationTime) i=g i 0 by simp [Matrix.mulVec,dotProduct,stationTime,Fin.sum_univ_succ]]
    change H.g p (L (eAxis i)) (L (eAxis 0))=H.g p (H.T p) (L (eAxis i))
    rw [time,actualMetric_symmetry H.g H.lorentz p]
  have norm : sharpNorm g stationTime=c30rOriginalF H p := by
    simp only [sharpNorm,dotProduct,col]
    simp [stationTime,Fin.sum_univ_succ,ξ,c30rOriginalF,time]
  ext i j
  change _=c30rGlobalSharpTensor Q s p (L (eAxis i)) (L (eAxis j))
  rw [c30rGlobalSharpEval]
  simp only [horizontalSharpMetric,horizontalSharpBase,norm,Matrix.smul_apply,smul_eq_mul,
    Matrix.sub_apply,rankTerm_slot,col]
  rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_original_killing_axis_reads_its_actual_canonical_rank_and_no_independent_mixed_columns
