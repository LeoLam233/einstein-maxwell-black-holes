import C30RSeat03SharpIdentity
import C30RSeatHorizontalGlobalTensor
import integration_tod3.RecoveryActualOriginalHarmonicProductChartReadsItsTrueStationaryAndSpaceJets

/-! Identify the scaled matrix in the far-field estimates with the pullback of the
actual canonical metric. Only the stationary time column is normalized. All vectors
used on both sides live at the same original point. -/
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4 Tod3.Recovery Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
 [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
set_option autoImplicit false

theorem the_same_normalized_original_rest_time_axis_reads_the_actual_global_Ernst_tensor_in_its_exact_constant_AF_units
    (H : ClassificationInput (M:=M) (S:=S)) (Q : ActualNormalizedErnstPotentials H)
    (p:M) (L:SpaceTimeModel→L[ℝ]TVec p) (time:L (eAxis 0)=H.T p)
    (s:ℝ) (pos:0<s) (one:s≤1) :
    let g:R4:=fun i j=>H.g p (L (eAxis i)) (L (eAxis j))
    let U:ℂ:=(1-actualPhysicalErnst H Q.a Q.b Q.ψ p)/2
    let v:C30RAFRankState:=(s,(g 0 0+1,U))
    0<c30rAFSharpD v→0<c30rAFSharpQ v→∀i j,
      c30rAFNormalizedSharpMatrix s g U i j =
        c30rGlobalSharpTensor Q s p ((c30rAFSharpLengthUnit s*c30rAFSharpUnit s i) • L (eAxis i))
          ((c30rAFSharpLengthUnit s*c30rAFSharpUnit s j) • L (eAxis j)) := by
  intro g U v Dp qp i j
  let ξ:=fun i:Ix4=>H.g p (H.T p) (L (eAxis i))
  have col (i:Ix4) : (g *ᵥ c30rAFTimeAxis) i=ξ i := by
    rw [show (g *ᵥ c30rAFTimeAxis) i=g i 0 by simp [Matrix.mulVec,dotProduct,c30rAFTimeAxis,Fin.sum_univ_succ]]
    change H.g p (L (eAxis i)) (L (eAxis 0))=H.g p (H.T p) (L (eAxis i))
    rw [time,actualMetric_symmetry H.g H.lorentz p]
  have norm : sharpNorm g c30rAFTimeAxis=c30rOriginalF H p := by
    simp only [sharpNorm,dotProduct,col]
    simp [c30rAFTimeAxis,Fin.sum_univ_succ,ξ,c30rOriginalF,time]
  have v00 : -(g 0 0)=c30rOriginalF H p := by change -(H.g p (L (eAxis 0)) (L (eAxis 0)))=_;rw [time];rfl
  have ed : ‖(s:ℂ)+(1-(s:ℂ))*U‖^2=actualPhysicalD H Q.a Q.b Q.ψ s p := by
    rw [Complex.sq_norm]
    change Complex.normSq _=Complex.normSq (denominator U (s:ℂ))
    congr 1
    unfold denominator;ring
  let f:=c30rSharpFactor Q s p
  have coeff : ‖(s:ℂ)+(1-(s:ℂ))*U‖^2 * (‖(s:ℂ)+(1-(s:ℂ))*U‖^2/sharpQ ((1-s)/(1+s)) (-(g 0 0)))^(-(2/3):ℝ)=f := by
    rw [ed,v00];exact mul_comm _ _
  have gm : horizontalSharpMetric g c30rAFTimeAxis ((1-s)/(1+s)) f i j=
      c30rGlobalSharpTensor Q s p (L (eAxis i)) (L (eAxis j)) := by
    rw [c30rGlobalSharpEval]
    simp only [horizontalSharpMetric,horizontalSharpBase,norm,Matrix.smul_apply,smul_eq_mul,
      Matrix.sub_apply,rankTerm_slot,col]
    rfl
  have exact0 : c30rAFNormalizedSharpMatrix s g U i j=
      ((c30rAFSharpLengthUnit s*c30rAFSharpUnit s i)*(c30rAFSharpLengthUnit s*c30rAFSharpUnit s j))*
        horizontalSharpMetric g c30rAFTimeAxis ((1-s)/(1+s))
          (‖(s:ℂ)+(1-(s:ℂ))*U‖^2 * (‖(s:ℂ)+(1-(s:ℂ))*U‖^2/sharpQ ((1-s)/(1+s)) (-(g 0 0)))^(-(2/3):ℝ)) i j :=
    c30r_normalized_family_is_exactly_original_horizontal_metric_in_its_true_units s g U pos one Dp qp i j
  rw [coeff,gm] at exact0
  rw [exact0]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

#print axioms the_same_normalized_original_rest_time_axis_reads_the_actual_global_Ernst_tensor_in_its_exact_constant_AF_units
end
end EMClassification.C30RSeatEnds
