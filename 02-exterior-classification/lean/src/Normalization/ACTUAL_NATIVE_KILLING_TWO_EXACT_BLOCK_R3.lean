import TOD2_NORM_ACTUAL_PHASE_MATRIX_READ_R5
import TOD2_NORM_ACTUAL_KILLING_TWO_ORDINARY_PRICE_R2
import TOD4_KOMAR_ACTUAL_TWO_R2

/-! The actual native d(T^flat) of the block f,b,h reads
exactly the tensor for which all required ordinary cut words
are paid. It uses the native coordinate derivative, never
a second field chosen to satisfy the same estimates. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxHeartbeats 3350000
set_option maxRecDepth 4550
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

def normNativeOriginalSpatialProjection : V4→L[ℝ]E :=
  (ContinuousLinearMap.snd ℝ ℝ E).comp normOriginalTailFrame.symm.toContinuousLinearMap

theorem norm_actual_normalized_Killing_native_exact_block
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (z:V4)
    (fr:DifferentiableAt ℝ f (normNativeOriginalSpatialProjection z))
    (br:∀i,DifferentiableAt ℝ (fun y=>b y i) (normNativeOriginalSpatialProjection z)) :
    let g : Cov2 := fun w=>normOriginalStationaryMetricBlock (f (normNativeOriginalSpatialProjection w))
      (b (normNativeOriginalSpatialProjection w)) (h (normNativeOriginalSpatialProjection w))
    ∀i j:Ix4,writtenKillingTwo g (fun _=>eAxis 0) z i j=
      normActualNormalizedKillingTwoOnCut f b (normNativeOriginalSpatialProjection z) i j := by
  intro g
  let P := normNativeOriginalSpatialProjection
  have pT : P (eAxis 0)=0 := by
    change (normOriginalTailFrame.symm (eAxis 0)).2=0
    rw [norm_cartesianWrittenTail_actual_time_axis]
  have pX (i:Ix3) : P (eAxis i.succ)=endUnitAxis i := by
    change (normOriginalTailFrame.symm (eAxis i.succ)).2=endUnitAxis i
    rw [norm_cartesianWrittenTail_actual_spatial_axis]
  have row₀ : (fun w:V4=>writtenKillingOne g (fun _=>eAxis 0) w 0)=(fun w=> -f (P w)) := by
    funext w
    change chartB g w (eAxis 0) (eAxis 0)=_
    rw [chartB_axes]
    rfl
  have row (j:Ix3) :
      (fun w:V4=>writtenKillingOne g (fun _=>eAxis 0) w j.succ)=(fun w=>b (P w) j) := by
    funext w
    change chartB g w (eAxis 0) (eAxis j.succ)=_
    rw [chartB_axes]
    rfl
  have d (U:E→ℝ) (R:DifferentiableAt ℝ U (P z)) (i:Ix4) :
      chartPartial (fun w=>U (P w)) z i=fderiv ℝ U (P z) (P (eAxis i)) := by
    have e : fderiv ℝ (fun w=>U (P w)) z=(fderiv ℝ U (P z)).comp P :=
      (R.hasFDerivAt.comp z P.hasFDerivAt).fderiv
    exact congrArg (fun D:V4→L[ℝ]ℝ=>D (eAxis i)) e
  have dt (i:Ix4) :
      chartPartial (fun w=>-f (P w)) z i= -(fderiv ℝ f (P z) (P (eAxis i))) := by
    have r := d (fun y=>-f y) fr.neg i
    rw [fderiv_fun_neg] at r
    exact r
  intro i j
  unfold writtenKillingTwo dOne
  refine Fin.cases ?_ (fun a=>?_) i
  · refine Fin.cases ?_ (fun b'=>?_) j
    · simp [normActualNormalizedKillingTwoOnCut]
    · rw [row b',row₀,d _ (br b'),dt,pT,pX]
      simp [normActualNormalizedKillingTwoOnCut,normActualOrdinaryPartial,P]
  · refine Fin.cases ?_ (fun b'=>?_) j
    · rw [row₀,row a,dt,d _ (br a),pT,pX]
      simp [normActualNormalizedKillingTwoOnCut,normActualOrdinaryPartial,P]
    · rw [row b',row a,d _ (br b'),d _ (br a),pX a,pX b']
      rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_normalized_Killing_native_exact_block
