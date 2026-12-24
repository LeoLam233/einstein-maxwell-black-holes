import TOD4_TOD5_S1_ACTUAL_REAL_OLD_AND_NEW_PHYSICAL_CLOCKS_GLUE_ONE_ACAUSAL_RELATIVELY_CLOSED_INTERFACE_IN_THE_ORIGINAL_DOC
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_NATIVE_STRICT_CONORMAL_IS_THE_ORIGINAL_MANIFOLD_CROSSING_CLOCK_ON_THE_SAME_ROOM_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2700000 in
/-- The physical inverse of a genuine temporal product takes
the new smooth height and its strict pulled-back conormal to
the original DOC's local crossing clock. Only the true zero
graph conormal is needed; it stays strict on a smaller genuine
physical room. Its signs are the exact band signs there. -/
theorem ClassificationInput.actualS1_the_same_smoothed_height_in_a_true_temporal_inverse_room_gives_its_own_new_band_crossing_clock
    (H : ClassificationInput (M:=M) (S:=S)) (W : Set H.outside) (Wo : IsOpen W) (d : H.outside→ℝ)
    (z : H.outside) (zW : z∈W) (dz : d z=0) (m : M)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel) (h : SpaceModel→ℝ) :
    let E := extChartAt STModel m
    let x := E z.val
    let q := F.symm x
    z.val∈E.source → x∈F.target →
    ContDiffAt ℝ ∞ F.symm x → ContDiffAt ℝ ∞ h q.2 →
    (∀ᶠ y in 𝓝 z,d y=(F.symm (E y.val)).1-h (F.symm (E y.val)).2) →
    (∀ v,ChartCausal (coordTensor H.g m) (writtenTime H.timeDirection m) x v →
      let w := fderiv ℝ F.symm x v
      0<w.1-fderiv ℝ h q.2 w.2) →
    ActualS1LocalPhysicalSideClock H (W∩{y|d y<0}) (W∩{y|0<d y}) z := by
  intro E x q zE xF FS HS dRead margin
  let b (w : ℝ×SpaceModel) := w.1-h w.2
  let c := b∘F.symm
  have bS : ContDiffAt ℝ ∞ b q := contDiffAt_fst.sub (HS.comp q contDiffAt_snd)
  have CS : ContDiffAt ℝ ∞ c x := bS.comp x FS
  let P := ContinuousLinearMap.fst ℝ ℝ SpaceModel
  let Q := ContinuousLinearMap.snd ℝ ℝ SpaceModel
  have Hd : HasFDerivAt h (fderiv ℝ h q.2) (Q q) := (HS.differentiableAt (by simp)).hasFDerivAt
  have D : HasFDerivAt b (P-(fderiv ℝ h q.2).comp Q) q :=
    P.hasFDerivAt.sub (Hd.comp q Q.hasFDerivAt)
  have J : fderiv ℝ c x=((P-(fderiv ℝ h q.2).comp Q).comp (fderiv ℝ F.symm x)) :=
    (D.comp x ((FS.differentiableAt (by simp)).hasFDerivAt)).fderiv
  have CP (v : SpaceTimeModel) (V : ChartCausal (coordTensor H.g m) (writtenTime H.timeDirection m) x v) :
      0<fderiv ℝ c x v := by
    rw [J,ContinuousLinearMap.comp_apply]
    exact margin v V
  obtain ⟨A,An,AS⟩ := CS.contDiffOn (m:=1) (by simp) (by simp)
  let B := interior A∩E.target
  have Bo : IsOpen B := isOpen_interior.inter (isOpen_extChartAt_target m)
  have xB : x∈B := ⟨mem_interior_iff_mem_nhds.mpr An,E.map_source zE⟩
  have bR : ContDiffOn ℝ 1 c B := AS.mono (inter_subset_left.trans interior_subset)
  let cone := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
    H.timelike_direction m (inter_subset_right : B⊆E.target)
  have bC : ContinuousOn (fderiv ℝ c) B := (bR.fderiv_of_isOpen Bo (m:=0) (by norm_num)).continuousOn
  have N := actualS1_original_conormal_stays_positive_on_nearby_true_future_directions
    (coordTensor H.g m) (writtenTime H.timeDirection m) B Bo x xB cone
    ((actualChartB_smooth H.g H.g_smooth m).continuousOn.mono inter_subset_right) (fderiv ℝ c) bC CP
  obtain ⟨L,LN,Lo,xL⟩ := mem_nhds_iff.mp N
  have LB : L⊆B := fun _ X=>(LN X).1
  let U := E.source∩E ⁻¹' L
  obtain ⟨Uo,US,future⟩ :=
    H.actualS1_strict_native_conormal_is_the_original_manifold_local_clock_differential
      m L Lo (LB.trans inter_subset_right) c (bR.mono LB) (fun _ V=>(LN V).2)
  have zU : z.val∈U := ⟨zE,xL⟩
  obtain ⟨G,GR,Go,zG⟩ := mem_nhds_iff.mp (dRead.and (Wo.eventually_mem zW))
  let Y : Set M := (Subtype.val : H.outside→M) '' G
  have Yo : IsOpen Y := H.actualOutside_isOpen.isOpenMap_subtype_val _ Go
  have zY : z.val∈Y := ⟨z,zG,rfl⟩
  have Z : (c∘E) z.val=0 := ((GR zG).1.symm.trans dz)
  refine ⟨U∩Y,c∘E,Uo.inter Yo,⟨zU,zY⟩,Z,US.mono inter_subset_left,?_,?_⟩
  · intro y Y'
    obtain ⟨w,I,eq⟩ := Y'.2
    obtain ⟨T,Hw⟩ := GR ((Subtype.ext eq : w=y) ▸ I)
    change d y=(c∘E) y.val at T
    rw [←T]
    exact ⟨⟨fun L=>⟨Hw,L⟩,fun L=>L.2⟩,⟨fun L=>⟨Hw,L⟩,fun L=>L.2⟩⟩
  · exact fun y Y'=>future y Y'.1

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_same_smoothed_height_in_a_true_temporal_inverse_room_gives_its_own_new_band_crossing_clock

