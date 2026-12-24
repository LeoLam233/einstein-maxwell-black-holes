import C30RSeatEndsOneAndTheSameInvolutiveSignedOpenRoomReflectsAllReturnInvariantFieldsAndKeepsTheirEntireOriginalClosedQuadrantWithoutChoosingANewNeighborhoodForEachParameter
import C30RSeatEndsEveryFixedParameterOfTheActualErnstMetricHasItsOwnPositiveQuadrantBoostGermAtAllFiniteFaceAxesUsingOnlyTheOriginalStationaryReturn
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open TopologicalSpace Metric Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


private theorem sharpBoostAxes (a:ℝ)(j:Ix4):gncActualFourQuadrantBoostCL a (eAxis j)=actualFaceBoostScalar a j • eAxis j:=by
 have h:=gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues a 0
 rw [(gnc_actual_four_quadrant_boost_has_true_fderiv a 0).fderiv] at h
 fin_cases j
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using h.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using h.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using h.2.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using h.2.2.2


private theorem zeroNormalSlots(z:E)(hz:actualGraphNormalRadius z=0):z 0=0 ∧ z 1=0:=by
 have jp:=actualFaceReflectLinear_fixes_axis z hz
 have each(n:Ix4)(rn:actualGraphFaceMetricSign n=(-1:ℝ)):z n=0:=by
   have hn:=congrArg (fun x:E=>x n) jp
   change actualFaceReflectLinear z n=z n at hn
   rw [actualFaceReflectLinear_slot,rn] at hn;linarith
 exact ⟨each 0 rfl,each 1 rfl⟩

private theorem cornerAmbientAxisIsReal (i:Ix4):actualFaceAmbientAxis i=eAxis i:=by
 apply PiLp.ext;intro j
 rw [actualFaceAmbientAxis_read]
 by_cases h:j=i
 · subst j;simp [eAxis]
 · simp [eAxis,h,Ne.symm h]


/-- The coordinate domain does not depend on the physical deformation parameter. -/
theorem one_and_the_same_original_signed_room_reflects_every_member_of_the_actual_stationary_canonical_family_and_reads_its_unchanged_true_spacetime_tensor_on_the_entire_positive_wedge
 (H:ClassificationInput (M:=M) (S:=S))(Qe:ActualNormalizedErnstPotentials H)
 (X:E→M)(T a:ℝ)(gt:1<a)(O:Opens E)
 (regular:∀z∈O,0<z 0→0<z 1→ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside)
 (ret:∀z∈O,0<z 0→0<z 1→X (gncActualFourQuadrantBoost a z)=H.flow.eval T (X z))
 (g:ℝ→Cov2)
 (physical:∀s∈Icc (0:ℝ) 1,∀x∈O,0<x 0→0<x 1→g s x=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) x)
 (sm:∀s∈Icc (0:ℝ) 1,∀z∈O,∀i j,ContDiffAt ℝ ∞ (fun w:ℝ×E=>g w.1 w.2 i j) (s,z))
 (p:E)(pO:p∈O)(p0:p 0=0)(p1:p 1=0):
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆O ∧ MapsTo actualFaceReflectLinear U U ∧
 ∀s∈Icc (0:ℝ) 1,let B:=actualFaceNullBlendedMetric (g s)
 (∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U) ∧ actualGraphFaceMetricPull B=B ∧
 (∀z∈U,0≤z 0→0≤z 1→B z=g s z) ∧
 (∀z∈U,0<z 0→0<z 1→B z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z):=by
 classical
 have axis:actualGraphNormalRadius p=0:=by simp [actualGraphNormalRadius,p0,p1]
 obtain ⟨U,up,sub,rev,field⟩:=one_fixed_open_symmetric_physical_room_about_the_true_or_virtual_corner_keeps_every_original_positive_wedge_return_field_with_all_its_own_smooth_spacetime_slots O p pO axis
 refine ⟨U,up,sub,rev,?_⟩
 intro s hs B
 let F:=gncActualFourQuadrantBoostCL a
 have cols(i:Ix4):F (actualFaceAmbientAxis i)=actualFaceBoostScalar a i • actualFaceAmbientAxis i:=by
   rw [cornerAmbientAxisIsReal,sharpBoostAxes]
 have fix(z:E)(_hz:z∈O)(zero:actualGraphNormalRadius z=0):F z=z:=by
   obtain ⟨a₀,b₀⟩:=zeroNormalSlots z zero
   exact (gnc_actual_four_quadrant_boost_is_same_linear_map a z).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a z a₀ b₀)
 have sw(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>g s z i j) O:=by
   intro z hz
   let k:E→ℝ×E:=fun w=>(s,w)
   have kk:ContDiffAt ℝ ∞ k z:=(contDiff_const.prodMk contDiff_id).contDiffAt
   have gg:ContDiffAt ℝ ∞ (fun w:ℝ×E=>g w.1 w.2 i j) (k z):=sm s hs z hz i j
   exact (gg.comp z kk).contDiffWithinAt
 have gm:=every_fixed_original_sharp_parameter_has_the_true_positive_wedge_boost_germ_at_every_point_of_the_axis_of_this_same_signed_room H Qe X T a gt O regular ret g physical
 obtain ⟨smooth,invariant,closed⟩:=field (g s) a gt F cols fix sw (by
   intro z hz zero i j;obtain ⟨z0,z1⟩:=zeroNormalSlots z zero;exact gm s hs z hz z0 z1 i j)
 exact ⟨smooth,invariant,closed,fun z hz z0 z1=>(closed z hz z0.le z1.le).trans (physical s hs z (sub hz) z0 z1)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_and_the_same_original_signed_room_reflects_every_member_of_the_actual_stationary_canonical_family_and_reads_its_unchanged_true_spacetime_tensor_on_the_entire_positive_wedge
