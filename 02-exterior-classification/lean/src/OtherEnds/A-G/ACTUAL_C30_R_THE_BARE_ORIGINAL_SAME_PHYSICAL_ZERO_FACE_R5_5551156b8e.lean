import TOD6_OTHER_END_ACTUAL_IN_EVERY_GENUINE_NORMALIZED_ORDINARY_HORIZON_ROOM_THE_FULL_ORIGINAL_PHYSICAL_METRIC_OF_ITS_ACTUAL_SWEEP_IS_THE_METRIC_OF_THE_SAME_ZERO_TIME_SCREEN_AFTER_DISCARDING_BOTH_NATIVE_TIME_COMPONENTS_R3
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_POINT_OF_A_SMALLER_ACTUAL_SMOOTH_CHART_AND_ITS_TRUE_RECEIVING_INVERSE_HAS_A_TWO_SIDED_INVERTIBLE_NATIVE_JACOBIAN_WITHOUT_POSITING_ANY_RANK_ON_THE_SWEEP_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

abbrev OriginalOneSheetWidePlane:=ℝ×(ℝ×ℝ)

def OriginalNormalizedSmoothNullLeafRoom.trueAffineExtendedRoom {H:ClassificationInput (M:=M) (S:=S)} {p:M}
    (A:OriginalNormalizedSmoothNullLeafRoom H p) (w:OriginalOneSheetWidePlane×ℝ):SpaceTimeModel:=
  extChartAt STModel p (A.toPhysical (w.1.1,(w.1.2,w.2)))

theorem OriginalNormalizedSmoothNullLeafRoom.the_true_ordinary_generator_flow_box_after_inserting_its_original_physical_spacetime_chart_has_bijective_differential_and_all_orders_regularities_throughout_one_genuine_neighborhood
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (A:OriginalNormalizedSmoothNullLeafRoom H p):
    let F:=A.trueAffineExtendedRoom
    ∀ᶠ w:OriginalOneSheetWidePlane×ℝ in 𝓝 0, F w∈(extChartAt STModel p).target ∧
      A.toPhysical (w.1.1,(w.1.2,w.2))∈(extChartAt STModel p).source ∧
      ContDiffAt ℝ ∞ F w ∧ Bijective (fderiv ℝ F w):=by
  intro F
  let D:=OriginalOneSheetWidePlane×ℝ
  let Q:=OriginalGeneratorTubeParameters
  let e:=extChartAt STModel p
  let a:D→Q:=fun w=>(w.1.1,(w.1.2,w.2))
  let b:Q→D:=fun z=>((z.1,z.2.1),z.2.2)
  have as:ContDiff ℝ ∞ a:=by dsimp [a];fun_prop
  have bs:ContDiff ℝ ∞ b:=by dsimp [b];fun_prop
  have at0:Tendsto a (𝓝 0) (𝓝 0):=as.continuous.continuousAt.tendsto
  have bt0:Tendsto b (𝓝 0) (𝓝 0):=bs.continuous.continuousAt.tendsto
  let P:D→M:=A.toPhysical ∘ a
  let B:SpaceTimeModel→D:=b ∘ A.read ∘ e.symm
  have P0:P 0=p:=A.to_zero
  have ps:p∈e.source:=mem_extChartAt_source p
  have et:e p∈e.target:=e.map_source ps
  have es:e.symm (e p)=p:=e.left_inv ps
  have F0:F 0=e p:=congrArg e P0
  have psmo:∀ᶠ w:D in 𝓝 0,ContMDiffAt 𝓘(ℝ,D) STModel ∞ P w:=(at0.eventually A.smooth_to).mono
    (fun w h=>h.comp w (contMDiffAt_iff_contDiffAt.mpr as.contDiffAt))
  have pt:Tendsto P (𝓝 0) (𝓝 p):=P0 ▸ psmo.self_of_nhds.continuousAt.tendsto
  have src:∀ᶠ w:D in 𝓝 0,P w∈e.source:=pt.eventually ((isOpen_extChartAt_source p).mem_nhds ps)
  have Fs:∀ᶠ w:D in 𝓝 0,ContDiffAt ℝ ∞ F w:=by
    filter_upwards [psmo,src] with w h v
    have ee:ContMDiffAt STModel STModel ∞ e (P w):=contMDiffAt_extChartAt' (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using v)
    exact contMDiffAt_iff_contDiffAt.mp (ee.comp w h)
  have er:ContMDiffAt STModel STModel ∞ e.symm (e p):=(contMDiffOn_extChartAt_symm (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds et)
  have rs:ContMDiffAt STModel 𝓘(ℝ,Q) ∞ A.read (e.symm (e p)):=by rw [es];exact A.smooth_read.self_of_nhds
  have Bsm:ContDiffAt ℝ ∞ B (F 0):=by
    rw [F0]
    have read:ContDiffAt ℝ ∞ (A.read ∘ e.symm) (e p):=contMDiffAt_iff_contDiffAt.mp (rs.comp (e p) er)
    exact bs.contDiffAt.comp (e p) read
  have left:B ∘ F=ᶠ[𝓝 (0:D)]id:=by
    filter_upwards [src,at0.eventually A.native_face] with w v h
    change b (A.read (e.symm (e (P w))))=w
    rw [e.left_inv v]
    change b (A.read (A.toPhysical (a w)))=w
    rw [h.1]
  have ert:Tendsto e.symm (𝓝 (F 0)) (𝓝 p):=by
    rw [F0];have k:=er.continuousAt.tendsto;rw [es] at k;exact k
  have right:F ∘ B=ᶠ[𝓝 (F 0)]id:=by
    have zt:F 0∈e.target:=by rw [F0];exact et
    filter_upwards [ert.eventually A.event_inverse,(isOpen_extChartAt_target p).mem_nhds zt] with z back z₁
    change e (A.toPhysical (A.read (e.symm z)))=z
    rw [back,e.right_inv z₁]
  have sj:=the_inverse_derivatives_of_two_genuine_smooth_inverse_chart_germs_work_at_every_nearby_point_in_one_and_the_same_source_neighborhood
    F B 0 (Fs.self_of_nhds.of_le (by simp)) (Bsm.of_le (by simp)) left right
  filter_upwards [src,Fs,sj] with w f h v;exact ⟨e.map_source f,f,h,v.1⟩
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_true_ordinary_generator_flow_box_after_inserting_its_original_physical_spacetime_chart_has_bijective_differential_and_all_orders_regularities_throughout_one_genuine_neighborhood
