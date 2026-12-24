import TOD2_NORM_ACTUAL_TWIST_WORDS_ARE_PHYSICAL_COVECTOR_R3
import TOD2_NORM_ACTUAL_PHYSICAL_TRANSVERSE_COORDS_R3
import TOD2_NORM_ACTUAL_TILTED_CARTESIAN_FRAME_COHERENCE_R4
import TOD2_NORM_ACTUAL_SAME_PLANAR_TWIST_FROM_RAW_R4

/-! The two components Ω and D are exact pullback readings
of the true normalized physical covector at the very same
off-plane collar point. This is needed before taking w
derivatives in the mixed twist equation. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4750
set_option maxHeartbeats 4420000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "V4" => SpaceTimeModel

def normActualNormalizedCollarNativeMark (Z:ℝ) (v:NormPlane→ℝ) (a:U) : V4 :=
  normOriginalTailFrame (0,normPhysicalUnscaledTransverseCollar Z v a)

theorem norm_actual_true_twist_reads_both_tilted_collar_axes
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ)
    (Z:ℝ) (v:NormPlane→ℝ) (a:U) (vr:ContDiffAt ℝ 2 v a.2)
    (fr:DifferentiableAt ℝ f (normPhysicalUnscaledTransverseCollar Z v a))
    (br:∀i,DifferentiableAt ℝ (fun y=>b y i) (normPhysicalUnscaledTransverseCollar Z v a)) :
    let P := normNativeOriginalSpatialProjection
    let g : Cov2 := fun z=>normOriginalStationaryMetricBlock (f (P z)) (b (P z)) (h (P z))
    let J := normActualNormalizedCollarNativeMark Z v
    let x := normPhysicalUnscaledTransverseCollar Z v a
    let F := normActualNativeTwistCutWords f b h x
    let W := sectionPullOne J (normNativeSourceTwist g 1)
    W a (1,0)=F (2:Ix3).succ ∧ ∀i:Fin 2,
      W a (0,normTruePlanarEndpointAxis i)=
        F i.castSucc.succ+fderiv ℝ v a.2 (normTruePlanarEndpointAxis i)*F (2:Ix3).succ := by
  intro P g J x F W
  let C := normPhysicalUnscaledTransverseCollar Z v
  let L : E→L[ℝ]V4 := normOriginalTailFrame.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  have cr := (norm_actual_physical_collar_map_is_C2 Z v a vr).differentiableAt (by decide)
  have df : fderiv ℝ J a=L.comp (fderiv ℝ C a) :=
    (L.hasFDerivAt.comp a cr.hasFDerivAt).fderiv
  have LX (i:Ix3) : L (endUnitAxis i)=eAxis i.succ := by
    apply normOriginalTailFrame.symm.injective
    exact (normOriginalTailFrame.symm_apply_apply _).trans (norm_cartesianWrittenTail_actual_spatial_axis i).symm
  have Px : P (J a)=x := by
    change (normOriginalTailFrame.symm (normOriginalTailFrame (0,x))).2=x
    rw [normOriginalTailFrame.symm_apply_apply]
  have read (i:Ix4) : normNativeSourceTwist g 1 (J a) (eAxis i)=F i := by
    have e := norm_actual_normalized_twist_covector_reads_same_raw_words f b h (J a)
      (Px.symm ▸ fr) (fun j=>Px.symm ▸ br j) i
    change normNativeSourceTwist g 1 (J a) (eAxis i)=normActualNativeTwistCutWords f b h (P (J a)) i at e
    rwa [Px] at e
  have V : fderiv ℝ C a (1,0)=endUnitAxis 2 := by
    have j := norm_actual_physical_w_and_horizontal_axes Z v a (vr.differentiableAt (by decide)) 0 1
    exact j.trans (by simp [normOriginalPlanarPhysicalPoint])
  constructor
  · change normNativeSourceTwist g 1 (J a) (fderiv ℝ J a (1,0))=_
    rw [df,ContinuousLinearMap.comp_apply,V,LX,read]
  · intro i
    let u := normTruePlanarEndpointAxis i
    have H : fderiv ℝ C a (0,u)=endUnitAxis i.castSucc+fderiv ℝ v a.2 u • endUnitAxis 2 := by
      rw [norm_actual_physical_w_and_horizontal_axes Z v a (vr.differentiableAt (by decide)) u 0,add_zero]
      fin_cases i <;> simp [u,normTruePlanarEndpointAxis,normOriginalPlanarPhysicalPoint]
    change normNativeSourceTwist g 1 (J a) (fderiv ℝ J a (0,u))=_
    rw [df,ContinuousLinearMap.comp_apply,H,map_add,map_smul,LX,LX,map_add,map_smul,read,read]
    rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_true_twist_reads_both_tilted_collar_axes
