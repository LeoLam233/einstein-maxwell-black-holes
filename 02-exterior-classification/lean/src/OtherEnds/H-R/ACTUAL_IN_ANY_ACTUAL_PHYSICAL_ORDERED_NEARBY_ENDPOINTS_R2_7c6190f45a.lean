import CHRONOLOGY_ACTUAL_TILTED_DATA_R2
import DOC_ORIGINAL_STATIONARY_CHRONOLOGY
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

theorem ClassificationInput.two_true_curves_in_the_same_original_spacetime_chart_with_strictly_future_timelike_difference_of_first_jets_admit_an_actual_timelike_segment_between_their_nearby_forward_endpoints
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (L:SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀:SpaceTimeModel)
    (u v:ℝ→SpaceTimeModel) (U V:SpaceTimeModel) (same:v 0=u 0)
    (target:z₀+L.symm (u 0)∈(extChartAt STModel p).target)
    (du:HasDerivAt u U 0) (dv:HasDerivAt v V 0)
    (cone:let B:=chronologyActualFrameMetric H.g p L z₀ (u 0)
      B (V-U) (V-U)<0 ∧ B (V-U) (chronologyActualFrameDirection H.timeDirection p L z₀ (u 0))<0):
    ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),TimelikePiece H.g H.timeDirection (chronologyActualFramePoint p L z₀ (u t)) (chronologyActualFramePoint p L z₀ (v t)):=by
  let O: Set SpaceTimeModel:=(fun x:SpaceTimeModel=>z₀+L.symm x) ⁻¹' (extChartAt STModel p).target
  let B:=chronologyActualFrameMetric H.g p L z₀
  let W:=chronologyActualFrameDirection H.timeDirection p L z₀
  let S:= {y : (SpaceTimeModel×SpaceTimeModel) | y.1∈O ∧ B y.1 y.2 y.2<0 ∧ B y.1 y.2 (W y.1)<0}
  have op:IsOpen O:=(isOpen_extChartAt_target p).preimage (continuous_const.add L.symm.continuous)
  have ws:ContinuousOn W O:=chronologyFixedFrame_actualDirection_continuous H.timeDirection H.direction_continuous p L z₀
  have bs (i j:Fin 4):ContinuousOn (fun x=>B x (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)) O:=
    (chronologyFixedFrame_actualCoefficients_smooth H.g H.g_smooth p L z₀ _ _).continuousOn
  have so:IsOpen S:=chronologyWrittenStrictCone_open B W O op ws bs
  have cn:((u 0),V-U)∈S:=⟨target,cone⟩
  obtain ⟨r,rp,big⟩:=chronologyWrittenOpen_rectangular so cn
  let f:=fun x:ℝ=>v x-u x
  have f₀:f 0=0:=sub_eq_zero.mpr same
  have hdf:HasDerivAt f (V-U) 0:=dv.sub du
  have sub:𝓝[>] (0:ℝ)≤𝓝[≠] (0:ℝ):=nhdsWithin_mono _ (fun t (h:0<t)=>h.ne')
  have secs:∀ᶠ t in 𝓝[>] (0:ℝ),slope f 0 t∈ball (V-U) r:=(hdf.tendsto_slope.mono_left sub).eventually (ball_mem_nhds _ rp)
  have ut:∀ᶠ t in 𝓝[>] (0:ℝ),u t∈ball (u 0) r:=du.continuousAt.continuousWithinAt (ball_mem_nhds _ rp)
  have vt:∀ᶠ t in 𝓝[>] (0:ℝ),v t∈ball (u 0) r:=dv.continuousAt.continuousWithinAt (by rw [same];exact ball_mem_nhds _ rp)
  filter_upwards [secs,ut,vt,self_mem_nhdsWithin] with t ht a b positive
  have tp:0<t:=positive
  have scale:t • slope f 0 t=v t-u t:=by
    rw [slope_def_module,f₀,sub_zero,sub_zero,smul_smul,mul_inv_cancel₀ tp.ne',one_smul]
  apply chronologyActualFrame_chord H.g H.timeDirection p L z₀ (ball (u 0) r) (convex_ball _ _)
    (fun z hz=>(big z hz (slope f 0 t) ht).1) (u t) (v t) a b
  intro z hz
  rw [←scale]
  exact chronologyWrittenCone_positiveScale (B z) (W z) (slope f 0 t) t tp (big z hz (slope f 0 t) ht).2
end
end EMClassification
#print axioms EMClassification.ClassificationInput.two_true_curves_in_the_same_original_spacetime_chart_with_strictly_future_timelike_difference_of_first_jets_admit_an_actual_timelike_segment_between_their_nearby_forward_endpoints
