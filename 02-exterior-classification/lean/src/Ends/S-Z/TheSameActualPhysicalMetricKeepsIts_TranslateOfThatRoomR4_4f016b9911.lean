import C30RSeatEndsTheTrueSpacelikeDiagonalOfTheSameSmoothNondegenerateTwoAxisMetricHasABoundedPhysicalMeanCurvatureAllTheWayToItsAngularZeroSectionR3
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryPrimitive
noncomputable section
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

theorem a_stationary_translate_of_every_original_material_room_reads_the_same_two_physical_fields_in_its_unchanged_coordinate_columns
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(s:ℝ):
 restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.g=restMassActualNativeSpacetimeTensorPull X H.g ∧
 restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.F=restMassActualNativeSpacetimeTensorPull X H.F:=by
 let I:=NativeSpaceTimeModel;let φ:=H.flow.eval s;let ψ:=H.flow.eval (-s)
 have ph:ContMDiff STModel STModel ∞ φ:=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
 have ps:ContMDiff STModel STModel ∞ ψ:=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
 have co:ψ ∘ (φ ∘ X)=X:=by funext q;change H.flow.eval (-s) (H.flow.eval s (X q))=X q;rw [←H.flow.add,neg_add_cancel,H.flow.zero]
 have both(z:E):restMassActualNativeSpacetimeTensorPull (φ∘X) H.g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ restMassActualNativeSpacetimeTensorPull (φ∘X) H.F z=restMassActualNativeSpacetimeTensorPull X H.F z:=by
  by_cases sm:MDifferentiableAt I STModel X z
  · have dx:=mfderiv_comp z ((ph _).mdifferentiableAt (by simp)) sm
    constructor <;>ext i j
    · change H.g (φ (X z)) (mfderiv I STModel (φ∘X) z _) (mfderiv I STModel (φ∘X) z _)=H.g (X z) _ _
      rw [dx];exact ((H.metric_stationary s).2 (X z) _ _).symm
    · change H.F (φ (X z)) (mfderiv I STModel (φ∘X) z _) (mfderiv I STModel (φ∘X) z _)=H.F (X z) _ _
      rw [dx];exact ((H.field_stationary s).2 (X z) _ _).symm
  · have no:¬MDifferentiableAt I STModel (φ∘X) z:=by
      intro h;apply sm;rw [←co];exact ((ps _).mdifferentiableAt (by simp)).comp z h
    have a:=mfderiv_zero_of_not_mdifferentiableAt sm;have b:=mfderiv_zero_of_not_mdifferentiableAt no
    constructor <;>ext i j
    · change H.g (φ (X z)) (mfderiv I STModel (φ∘X) z _) (mfderiv I STModel (φ∘X) z _)=H.g (X z) (mfderiv I STModel X z _) (mfderiv I STModel X z _)
      rw [a,b];change ((H.g (φ (X z))) 0) 0=((H.g (X z)) 0) 0;simp
    · change H.F (φ (X z)) (mfderiv I STModel (φ∘X) z _) (mfderiv I STModel (φ∘X) z _)=H.F (X z) (mfderiv I STModel X z _) (mfderiv I STModel X z _)
      rw [a,b];change ((H.F (φ (X z))) 0) 0=((H.F (X z)) 0) 0;simp
 exact ⟨funext fun z=>(both z).1,funext fun z=>(both z).2⟩

theorem two_actual_metrics_reading_one_physical_germ_have_the_same_diagonal_mean_curvature
 (G B:Cov2)(z:E)(eqn:G=ᶠ[𝓝 z]B):
 originalDiagonalMeanCurvature G z=originalDiagonalMeanCurvature B z:=by
 have atz:=eqn.self_of_nhds
 have base(i j:Ix4):(fun w=>G w i j)=ᶠ[𝓝 z]fun w=>B w i j:=by filter_upwards [eqn] with w hw;rw [hw]
 have n(i:Ix4):(fun w=>originalDiagonalUnitNormal G w i)=ᶠ[𝓝 z]fun w=>originalDiagonalUnitNormal B w i:=by
  filter_upwards [eqn] with w hw;simp only [originalDiagonalUnitNormal,originalDiagonalInverseSquare,originalDiagonalSharp,hw]
 have p(i j k:Ix4):chartPartial (fun w=>G w i j) z k=chartPartial (fun w=>B w i j) z k:=DFunLike.congr_fun (base i j).fderiv_eq _
 have pn(i:Ix4):chartPartial (fun w=>originalDiagonalUnitNormal G w i) z i=chartPartial (fun w=>originalDiagonalUnitNormal B w i) z i:=DFunLike.congr_fun (n i).fderiv_eq _
 unfold originalDiagonalMeanCurvature chartVectorDivergence christoffel
 simp only [pn,p,atz,fun i=>(n i).self_of_nhds]

/-- The curvature estimate for the physical time-zero diagonal holds on
each stationary translate, in the original physical metric in every
translated material room. Only the positive quadrant is assigned events. -/
theorem one_actual_smooth_two_axis_extension_with_timelike_diagonal_at_its_corner_pays_the_true_mean_curvature_bound_for_the_physical_tubes_at_every_stationary_translate
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(G:Cov2)(U:Set E)(uo:IsOpen U)(x:E)(xu:x∈U)
 (sm:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)(nd:∀z∈U,(G z).det≠0)
 (quad:∀z∈U,0<z 0→0<z 1→G z=restMassActualNativeSpacetimeTensorPull X H.g z)
 (neg:originalDiagonalInverseSquare G x<0):
 ∃O:Set E,IsOpen O ∧ x∈O ∧ O⊆U ∧ ∃K>0,∀z∈O,0<z 0→0<z 1→
 ∀s:ℝ,let B:=restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.g
 originalDiagonalInverseSquare B z<0 ∧
 originalDiagonalMeanCurvature B z=originalDiagonalMeanCurvature G z ∧ |originalDiagonalMeanCurvature B z|<K:=by
 obtain ⟨O,oo,ox,sub,K,kp,fee⟩:=the_genuine_nonnull_diagonal_level_of_a_smooth_two_axis_metric_has_one_bounded_mean_curvature_in_its_whole_original_room G U uo x xu sm nd neg
 refine ⟨O,oo,ox,sub,K,kp,?_⟩
 intro z zo za zb s B
 have t:B=restMassActualNativeSpacetimeTensorPull X H.g:=(a_stationary_translate_of_every_original_material_room_reads_the_same_two_physical_fields_in_its_unchanged_coordinate_columns H X s).1
 have az(i:Ix4):Continuous (fun z:E=>z i):=(axisRead i).continuous
 have e:G=ᶠ[𝓝 z]B:=by
  filter_upwards [uo.mem_nhds (sub zo),((az 0).continuousAt.eventually (Ioi_mem_nhds za)),((az 1).continuousAt.eventually (Ioi_mem_nhds zb))] with w wu a b
  rw [t];exact quad w wu a b
 obtain ⟨ng,_,_,bd⟩:=fee z zo
 have eqv:=two_actual_metrics_reading_one_physical_germ_have_the_same_diagonal_mean_curvature G B z e
 refine ⟨?_,eqv.symm,eqv ▸ bd⟩
 simpa only [originalDiagonalInverseSquare,originalDiagonalSharp,←e.self_of_nhds] using ng
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_actual_smooth_two_axis_extension_with_timelike_diagonal_at_its_corner_pays_the_true_mean_curvature_bound_for_the_physical_tubes_at_every_stationary_translate
