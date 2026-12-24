import C30RSeatEndsThePhysicalWriterOfThePositiveQuadrantOfEveryOriginalRegisteredGaussianArmHasASmoothFourDimensionalInverseInItsOwnFermiRoomWithoutAdjoiningAMissingVertexR3
import TOD2_FORWARD_KN_ACTUAL_A_GENUINE_NEGATIVE_INVERSE_NORM_OF_THE_FOUR_RADIAL_COVECTOR_ROWS_PRODUCES_THE_TRUE_TIMELIKE_DUAL_OF_THE_PHYSICAL_SCALAR_ITSELF_UNDER_A_REAL_CHART_M76
open Set Filter Function Topology
open scoped Topology ContDiff Manifold Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3 ClassificationInput Tod3.RestHarmonic Tod3.Recovery Tod3.StationaryTransform Tod4 WedgeEdge
open SpinClifford StationaryRicci ChartCovariance
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Only the actual positive Gaussian room is used.  In its literal smooth
local inverse the genuine geometric radial functional is the coordinate
one-form dr. Raising that form in the original metric produces a timelike
vector of squared length the same inverse radial entry, with no new chart. -/
theorem the_inverse_radial_slot_of_the_physical_writer_is_the_genuine_squared_length_of_the_actual_spacetime_radial_gradient_on_its_own_open_material_germ
    (H:ClassificationInput (M:=M) (S:=S))(Y:SpaceTimeModel→M)(z:SpaceTimeModel)
    (P:M→ℝ)(reg:PhysicalRegularAt Y z)(read:(axisRead 1:SpaceTimeModel→ℝ)=ᶠ[𝓝 z](P∘Y))
    (ug:IsUnit ((restMassActualNativeSpacetimeTensorPull Y H.g z).det)):
    (ContMDiffAt STModel RModel ∞ P (Y z)) ∧
    ∃w:TVec (Y z),(∀t,mfderiv STModel RModel P (Y z) t=H.g (Y z) w t) ∧
      H.g (Y z) w w=((restMassActualNativeSpacetimeTensorPull Y H.g z)⁻¹) 1 1:=by
  classical
  let G:=restMassActualNativeSpacetimeTensorPull Y H.g
  obtain ⟨B,bz,same,ys,bs⟩:=a_full_rank_actual_fermi_coordinate_writer_gives_a_smooth_ambient_inverse_of_the_same_physical_map_at_its_actual_source Y z reg
  have val:Y z=B z:=same.eq_of_nhds
  have smoothB:ContMDiffAt STModel STModel ∞ (fun v=>B v) z:=ys.congr_of_eventuallyEq same.symm
  have bs₀:ContMDiffAt STModel STModel ∞ B.symm (B z):=val ▸ bs
  have hit:(axisRead 1:SpaceTimeModel→ℝ)=ᶠ[𝓝 z](P∘B):=read.trans (same.fun_comp P)
  have bw:Tendsto B.symm (𝓝 (B z)) (𝓝 z):=by simpa only [B.left_inv bz] using bs₀.continuousAt.tendsto
  have germ:P=ᶠ[𝓝 (B z)]((axisRead 1:SpaceTimeModel→ℝ)∘B.symm):=by
    filter_upwards [B.open_target.mem_nhds (B.map_source bz),bw.eventually hit] with q hq h
    change P q=axisRead 1 (B.symm q)
    exact ((congrArg P (B.right_inv hq)).symm).trans h.symm
  have der:(mfderiv STModel STModel Y z)=(mfderiv STModel STModel B z):=same.mfderiv_eq
  have sy:(G z).transpose=G z:=by
    ext i j
    exact actualMetric_symmetry H.g H.lorentz _ _ _
  have slots(i j:Ix4):G z i j=H.g (B z) (mfderiv STModel STModel B z (eAxis i)) (mfderiv STModel STModel B z (eAxis j)):=by
    change H.g (Y z) (mfderiv STModel STModel Y z (eAxis i)) (mfderiv STModel STModel Y z (eAxis j))=_
    rw [der,val]
  obtain ⟨_,w,eq,price⟩:=kn_actual_the_four_inverse_metric_rows_of_a_genuine_chart_determine_a_physical_metric_dual_of_its_original_scalar_with_exactly_the_same_signed_squared_length H.g P B z bz (smoothB.mdifferentiableAt (by simp)) (bs₀.mdifferentiableAt (by simp)) (axisRead 1) hit (axisRead 1).differentiableAt G ug sy slots
  have χ(i:Ix4):chartPartial (axisRead (1:Ix4)) z i=if i=1 then 1 else 0:=by
    unfold chartPartial
    rw [(axisRead (1:Ix4)).hasFDerivAt.fderiv]
    by_cases h:i=1
    · subst i;simp [axisRead,eAxis]
    · simp [axisRead,eAxis,h,Ne.symm h]
  have norm:frameTwoEval (G z)⁻¹ (chartPartial (axisRead 1) z) (chartPartial (axisRead 1) z)=((G z)⁻¹) 1 1:=by
    simp [frameTwoEval,Matrix.mulVec,dotProduct,χ,ite_mul,mul_ite]
  have c:ContMDiffAt STModel RModel ∞ P (B z):=
    (((axisRead (1:Ix4)).contDiff.contMDiff.contMDiffAt).comp (B z) bs₀).congr_of_eventuallyEq germ
  rw [val]
  exact ⟨c,w,eq,price.trans norm⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_inverse_radial_slot_of_the_physical_writer_is_the_genuine_squared_length_of_the_actual_spacetime_radial_gradient_on_its_own_open_material_germ
