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
theorem the_material_coordinate_expression_of_a_true_physical_clock_gives_its_actual_smooth_spacetime_germ_and_the_identical_squared_norm_of_its_physical_metric_dual
    (H:ClassificationInput (M:=M) (S:=S))(Y:SpaceTimeModel→M)(z:SpaceTimeModel)
    (P:M→ℝ)(f:SpaceTimeModel→ℝ)(sf:ContDiffAt ℝ ∞ f z)(reg:PhysicalRegularAt Y z)(read:f=ᶠ[𝓝 z](P∘Y))
    (ug:IsUnit ((restMassActualNativeSpacetimeTensorPull Y H.g z).det)):
    (ContMDiffAt STModel RModel ∞ P (Y z)) ∧
    ∃w:TVec (Y z),(∀t,mfderiv STModel RModel P (Y z) t=H.g (Y z) w t) ∧
      H.g (Y z) w w=frameTwoEval (restMassActualNativeSpacetimeTensorPull Y H.g z)⁻¹ (chartPartial f z) (chartPartial f z):=by
  classical
  let G:=restMassActualNativeSpacetimeTensorPull Y H.g
  obtain ⟨B,bz,same,ys,bs⟩:=a_full_rank_actual_fermi_coordinate_writer_gives_a_smooth_ambient_inverse_of_the_same_physical_map_at_its_actual_source Y z reg
  have val:Y z=B z:=same.eq_of_nhds
  have smoothB:ContMDiffAt STModel STModel ∞ (fun v=>B v) z:=ys.congr_of_eventuallyEq same.symm
  have bs₀:ContMDiffAt STModel STModel ∞ B.symm (B z):=val ▸ bs
  have hit:f=ᶠ[𝓝 z](P∘B):=read.trans (same.fun_comp P)
  have bw:Tendsto B.symm (𝓝 (B z)) (𝓝 z):=by simpa only [B.left_inv bz] using bs₀.continuousAt.tendsto
  have germ:P=ᶠ[𝓝 (B z)](f∘B.symm):=by
    filter_upwards [B.open_target.mem_nhds (B.map_source bz),bw.eventually hit] with q hq h
    change P q=f (B.symm q)
    exact ((congrArg P (B.right_inv hq)).symm).trans h.symm
  have der:(mfderiv STModel STModel Y z)=(mfderiv STModel STModel B z):=same.mfderiv_eq
  have sy:(G z).transpose=G z:=by
    ext i j
    exact actualMetric_symmetry H.g H.lorentz _ _ _
  have slots(i j:Ix4):G z i j=H.g (B z) (mfderiv STModel STModel B z (eAxis i)) (mfderiv STModel STModel B z (eAxis j)):=by
    change H.g (Y z) (mfderiv STModel STModel Y z (eAxis i)) (mfderiv STModel STModel Y z (eAxis j))=_
    rw [der,val]
  obtain ⟨_,w,eq,price⟩:=kn_actual_the_four_inverse_metric_rows_of_a_genuine_chart_determine_a_physical_metric_dual_of_its_original_scalar_with_exactly_the_same_signed_squared_length H.g P B z bz (smoothB.mdifferentiableAt (by simp)) (bs₀.mdifferentiableAt (by simp)) f hit (sf.differentiableAt (by simp)) G ug sy slots
  have sfB:ContMDiffAt STModel RModel ∞ f (B.symm (B z)):=by rw [B.left_inv bz];exact sf.contMDiffAt
  have c:ContMDiffAt STModel RModel ∞ P (B z):=
    (sfB.comp (B z) bs₀).congr_of_eventuallyEq germ
  rw [val]
  exact ⟨c,w,eq,price⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_material_coordinate_expression_of_a_true_physical_clock_gives_its_actual_smooth_spacetime_germ_and_the_identical_squared_norm_of_its_physical_metric_dual
