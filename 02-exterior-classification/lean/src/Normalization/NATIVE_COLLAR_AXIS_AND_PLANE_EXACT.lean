import TOD2_NORM_ACTUAL_COLLAR_TWIST_PHYSICAL_GERM_R2
import TOD2_NORM_ACTUAL_PLANE_DPHI_EQUALS_HELICITY_ROW_R4

/-! The same physical spacetime map restricted to w=0 is
the selected planar section. The vertical direction lands
on actual native axis 3. In particular the horizontal
derivative of the pulled physical form is literally the
already verified planar derivative, with its sign unchanged. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped ContDiff Topology ComplexConjugate
noncomputable section
set_option maxRecDepth 4460
set_option maxHeartbeats 4000000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "V" => SpaceTimeModel
local notation "X" => NormPlane

theorem norm_actual_native_collar_mark_C2_and_vertical
    (Z:ℝ) (v:X→ℝ) (x:U) (vr:ContDiffAt ℝ 2 v x.2) :
    let P := normActualNormalizedCollarNativeMark Z v
    ContDiffAt ℝ 2 P x ∧
      fderiv ℝ P x (normTransverseVerticalDirection)=eAxis 3 := by
  intro P
  let L : E→L[ℝ]V := normOriginalTailFrame.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let J := normPhysicalUnscaledTransverseCollar Z v
  have J2 := norm_actual_physical_collar_map_is_C2 Z v x vr
  have P2 : ContDiffAt ℝ 2 P x := L.contDiff.contDiffAt.comp x J2
  refine ⟨P2,?_⟩
  have v0 : fderiv ℝ J x (1,0)=endUnitAxis (2:Ix3) := by
    have q := norm_actual_physical_w_and_horizontal_axes Z v x (vr.differentiableAt (by decide)) 0 1
    exact q.trans (by simp [normOriginalPlanarPhysicalPoint])
  have D : fderiv ℝ P x=L.comp (fderiv ℝ J x) :=
    (L.hasFDerivAt.comp x (J2.differentiableAt (by decide)).hasFDerivAt).fderiv
  change fderiv ℝ P x (1,0)=eAxis 3
  rw [D,ContinuousLinearMap.comp_apply,v0]
  change normOriginalTailFrame (0,endUnitAxis (2:Ix3))=eAxis 3
  apply normOriginalTailFrame.symm.injective
  exact (normOriginalTailFrame.symm_apply_apply _).trans
    (norm_cartesianWrittenTail_actual_spatial_axis (2:Ix3)).symm

theorem norm_actual_original_planar_section_is_unscaled_collar_zero
    (Z:ℝ) (z0:0<Z) (v:X→ℝ) :
    (fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x))=
      normActualNormalizedCollarNativeMark Z v ∘ (ContinuousLinearMap.inr ℝ ℝ X) := by
  funext x
  have q := norm_actual_physical_unscaled_same_collar Z z0 v ((0,x):U)
  have c : normNormalizedFromPhysicalTransverse Z ((0,x):U)=(0,x) := by simp [normNormalizedFromPhysicalTransverse]
  rw [c] at q
  change normOriginalTailFrame (0,normPhysicalTransverseCollarPoint Z v (0,x))=
    normOriginalTailFrame (0,normPhysicalUnscaledTransverseCollar Z v (0,x))
  rw [q]

theorem norm_actual_native_collar_horizontal_reads_same_plane
    (Z:ℝ) (z0:0<Z) (v:X→ℝ) (x:X) (vr:ContDiffAt ℝ 2 v x)
    (W:SectionCovector V) (u:X) :
    let J := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
    let P := normActualNormalizedCollarNativeMark Z v
    sectionPullOne J W x u=sectionPullOne P W (0,x) (0,u) := by
  intro J P
  let I : X→L[ℝ]U := ContinuousLinearMap.inr ℝ ℝ X
  have e : J=P ∘ I := norm_actual_original_planar_section_is_unscaled_collar_zero Z z0 v
  have jx : J x=P (0,x) := congrFun e x
  have dp := (norm_actual_native_collar_mark_C2_and_vertical Z v (0,x) vr).1.differentiableAt (by decide)
  have p : fderiv ℝ J x=(fderiv ℝ P (0,x)).comp I := by
    rw [e]
    exact (dp.hasFDerivAt.comp x I.hasFDerivAt).fderiv
  unfold sectionPullOne
  rw [jx,p,ContinuousLinearMap.comp_apply]
  rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_native_collar_mark_C2_and_vertical
#print axioms EMClassification.norm_actual_original_planar_section_is_unscaled_collar_zero
#print axioms EMClassification.norm_actual_native_collar_horizontal_reads_same_plane
