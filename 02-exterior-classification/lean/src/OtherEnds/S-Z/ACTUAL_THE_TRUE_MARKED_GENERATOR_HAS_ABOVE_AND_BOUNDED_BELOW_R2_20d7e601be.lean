import TOD6_OTHER_END_ACTUAL_THE_GENUINE_FOUR_COLUMN_JACOBIAN_HAS_TWO_SIDED_BOUNDS_ON_ONE_OPEN_MARKED_FRAME_ROOM_FROM_ITS_INVERTIBLE_CENTER_AND_CONTINUITY_ONLY_AT_THE_UNIT_SPHERE_R2
import TOD6_OTHER_END_ACTUAL_ALONG_A_TRUE_ORIGINAL_MARKED_GENERATOR_THE_FULL_FOUR_COLUMN_WRITTEN_JET_AGREES_WITH_ITS_NATIVE_TUBE_AND_IS_JOINTLY_SMOOTH_IN_LAUNCH_FRAME_AND_TEST_DIRECTION_R2
import TOD6_OTHER_END_ACTUAL_THE_REAL_ORDINARY_MARKED_ORBIT_SUPPLIES_ITS_INVERTIBLE_CENTER_DIFFERENTIAL_AND_FOUR_TRUE_PHYSICAL_COLUMNS_WITHOUT_A_PRESCRIBED_JACOBIAN_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def originalMarkedTubeClockHeightInvolution : OriginalGeneratorTubeParameters≃L[ℝ]OriginalGeneratorTubeParameters :=
  let u:OriginalGeneratorTubeParameters≃ₗ[ℝ]OriginalGeneratorTubeParameters:={
    toFun := fun q => (q.2.2,(q.2.1,q.1))
    invFun := fun q => (q.2.2,(q.2.1,q.1))
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  u.toContinuousLinearEquiv

/-- There is now a room in the actual ambient marked states whose size
also works for displaced centers and all unit directions. It is the
derivative of the same incoming orbit's physical Ψ when read along the
orbit. No lower margin or local equivalence is given as an input. -/
theorem ClassificationInput.other_end_actual_the_real_ordinary_marked_axis_pays_two_sided_uniform_control_on_all_directions_in_a_whole_original_frame_room
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ)
    (L W:(a:M)→TVec a) (E:Fin 2→ℝ→SpaceTimeModel) (s:ℝ)
    (hW:∀ u∈(extChartAt STModel (γ s)).target,ContDiffAt ℝ ∞ (writtenTime W (γ s)) u)
    (hS:LightScreen (H.g (γ s)) (L (γ s)) (E 0 s) (E 1 s)) (hk:H.g (γ s) (L (γ s)) (L (γ s))=0)
    (hPair:H.g (γ s) (L (γ s)) (W (γ s))≠0) (hFuture:H.g (γ s) (L (γ s)) (H.timeDirection (γ s))<0)
    (hDyn:let j:=γ s;∀ t:ℝ,γ t∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame γ L E j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    let j:=γ s
    let e:=extChartAt STModel j
    let B:=e ∘ H.originalChartDoubleExponentialFromMarkedState j W
    let Z:=writtenOriginalMarkedFrame γ L E j
    let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
    let J:=fun u:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState) => (fderiv ℝ B u).comp (genuineFourColumnMarkedInput (G u.2.2))
    ∃ δ a C:ℝ,0<δ ∧ 0<a ∧ 0<C ∧ ∀ u:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState),‖u-(0,(0,Z s))‖<δ →
      ∀ v:OriginalGeneratorTubeParameters,‖v‖=1 → a≤‖J u v‖ ∧ ‖J u v‖≤C := by
  let j:=γ s
  let e:=extChartAt STModel j
  let B:=e ∘ H.originalChartDoubleExponentialFromMarkedState j W
  let Z:=writtenOriginalMarkedFrame γ L E j
  let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
  let J:=fun u:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState) => (fderiv ℝ B u).comp (genuineFourColumnMarkedInput (G u.2.2))
  let q:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState):=(0,(0,Z s))
  let y:OriginalGeneratorTubeParameters:=(0,(0,s))
  have hs:j∈e.source:=mem_extChartAt_source _
  have hd:e.symm (Z s).1.1=j:=e.left_inv hs
  have hP:H.g (e.symm (Z s).1.1) (chartBackward j (e.symm (Z s).1.1) (Z s).1.2) (W (e.symm (Z s).1.1))≠0:=by
    rw [hd]
    exact (congrArg (fun z:SpaceTimeModel => H.g j z (W j)) (chartBackward_forward j j hs (L j))).trans_ne hPair
  have ht:horizonScreenGramDet (H.g j) (E 0 s) (E 1 s)≠0:=
    (congrArg₂ (·-·) (congrArg₂ (·*·) hS.XX hS.YY) (congrArg (fun t:ℝ => t^2) hS.XY)).trans_ne (by norm_num)
  have hGr:horizonScreenGramDet (H.g (e.symm (Z s).1.1)) (chartBackward j (e.symm (Z s).1.1) (Z s).2.1) (chartBackward j (e.symm (Z s).1.1) (Z s).2.2)≠0:=by
    rw [hd]
    exact (congrArg₂ (horizonScreenGramDet (H.g j)) (chartBackward_forward j j hs (E 0 s)) (chartBackward_forward j j hs (E 1 s))).trans_ne ht
  have hNative:=H.other_end_actual_joint_written_four_column_jet_is_the_true_native_orbit_differential_throughout_a_common_local_room j γ hγ L W E s hs hW hP hGr hDyn
  obtain ⟨A,hA,_⟩:=H.other_end_actual_canonical_marked_tube_has_a_true_invertible_axis_derivative_with_the_four_genuine_columns γ hγ L W E s hW hS hk hPair hFuture hDyn
  let I:=originalMarkedTubeClockHeightInvolution
  have hd0:HasFDerivAt (e ∘ H.originalMarkedOrbitTube γ L W E) (J q) y:=hNative.2.self_of_nhds
  have hdA:HasFDerivAt (e ∘ H.originalMarkedOrbitTube γ L W E) (I.trans A).toContinuousLinearMap y:=
    hA.comp y I.toContinuousLinearMap.hasFDerivAt
  have hEq:J q=(I.trans A).toContinuousLinearMap:=hd0.unique hdA
  exact horizon_actual_own_frame_jet_has_a_uniform_upper_and_lower_sphere_margin_in_its_open_parameter_room J q (I.trans A)
    (fun v => DFunLike.congr_fun hEq v) (fun v _ => (hNative.1 v).continuousAt)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_real_ordinary_marked_axis_pays_two_sided_uniform_control_on_all_directions_in_a_whole_original_frame_room
