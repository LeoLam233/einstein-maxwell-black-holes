import C30RSeatEndsExpOpen
import C30RSeatEndsCornerNormalModel
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_SEPARATED_CORNER_LABEL_HAS_THE_FULL_SMOOTH_TWO_NORMAL_EXPONENTIAL_GERM_OF_ITS_OWN_TWO_FOOT_FIELDS_WITH_A_REAL_INVERSE_FOR_BOTH_SIGNED_AXES_AND_ALL_ANGULAR_COORDINATES_R7
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
set_option backward.isDefEq.respectTransparency false

/-- Smoothness in one actual four-dimensional neighbourhood of the lip,
rather than a different neighbourhood for each differentiation order. -/
theorem registered_original_corner_unit_material_exponential_is_smooth_in_a_fixed_open_four_dimensional_room
    {H:ClassificationInput (M:=M) (S:=S)} {l:ActualS1OriginalLabel H}(A:H.ActualDoubleAxisMark l) :
    let p:=l.point;let e:=extChartAt STModel p
    let Y:=OriginalCornerTransversePlane A.room.axis;let E:=ℝ×ℝ×Y
    let Q:=A.room.actualAngularLipImmersion;let J:=e∘Q
    let k:=fun b:Bool=>fun y:Y=>fderiv ℝ (e∘(A.foot b).flow) (y,0) ((0,1):Y×ℝ)
    let B:=fun z:E=>Q z.2.2
    let v:=fun z:E=>chartBackward p (B z) (z.1 • ((1:ℝ) • k true z.2.2)+z.2.1 • ((1:ℝ) • k false z.2.2))
    let F:=fun z:E=>H.actualExpBase (B z,v z)
    ∀ᶠ y:Y in 𝓝 0,∀ᶠ z:E in 𝓝 (0,0,y), F z∈e.source ∧ ContDiffAt ℝ ∞ (e∘F) z := by
  classical
  intro p e Y E Q J k B v F
  let Z:E→L[ℝ]Y:=(ContinuousLinearMap.snd ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y))
  let t:E→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)
  let r:E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y))
  let V:E→SpaceTimeModel:=fun z=>t z • (k true (Z z))+r z • (k false (Z z))
  have frames:∀ᶠ y:Y in 𝓝 0, Q y∈e.source ∧ ContDiffAt ℝ ∞ J y ∧
      ContDiffAt ℝ ∞ (k true) y ∧ ContDiffAt ℝ ∞ (k false) y :=
    A.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood.mono
      (fun y h=>⟨h.1,h.2.1,(h.2.2.1 true).1,(h.2.2.1 false).1⟩)
  have cq:∀ᶠ y:Y in 𝓝 0,ContinuousAt Q y:=by
    let i:Y→L[ℝ](Y×ℝ):=ContinuousLinearMap.inl ℝ Y ℝ
    have i0:i 0=0:=map_zero _
    have it:Tendsto i (𝓝 0) (𝓝 (0:Y×ℝ)):=i0 ▸ i.continuous.tendsto 0
    have same:Q=ᶠ[𝓝 (0:Y)] (A.foot true).flow∘i:=(A.foot true).lip.mono (fun y h=>h.symm)
    filter_upwards [eventually_eventually_nhds.mpr same,it.eventually (A.foot true).flow_smooth] with y sg sm
    have c:ContinuousAt ((A.foot true).flow ∘ (i:Y→Y×ℝ)) y:=sm.continuousAt.comp i.continuous.continuousAt
    change Tendsto Q (𝓝 y) (𝓝 (Q y))
    rw [sg.self_of_nhds]
    exact (tendsto_congr' sg).mpr c.tendsto
  filter_upwards [eventually_eventually_nhds.mpr frames,cq,A.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges] with y fr cy fn
  let z:E:=(0,0,y)
  have yz:Z z=y:=rfl
  have zt:Tendsto Z (𝓝 z) (𝓝 y):=Z.continuous.tendsto z
  have a:=zt.eventually fr
  have base:B z∈e.source:=fr.self_of_nhds.1
  have bc:ContinuousAt B z := by
    change ContinuousAt (Q∘(Z:E→Y)) z
    exact (show ContinuousAt Q (Z z) from cy).comp (f:=Z) (show ContinuousAt (Z:E→Y) z from Z.continuous.continuousAt)
  have bs:∀ᶠ w:E in 𝓝 z,ContDiffAt ℝ ∞ (fun x=>e (B x)) w:=a.mono (fun w h=>h.2.1.comp w Z.contDiff.contDiffAt)
  have vis:(fun w:E=>chartForward p (B w) (v w))=ᶠ[𝓝 z]V:=by
    filter_upwards [a] with w fr'
    change chartForward p (B w) (chartBackward p (B w) _) = _
    rw [chartForward_backward p (B w) fr'.1]
    simp only [V,one_smul];rfl
  have vs:∀ᶠ w:E in 𝓝 z,ContDiffAt ℝ ∞ (fun x=>chartForward p (B x) (v x)) w:=by
    filter_upwards [a,eventually_eventually_nhds.mpr vis] with w h eq
    have sv:ContDiffAt ℝ ∞ V w:=(t.contDiff.contDiffAt.smul (h.2.2.1.comp w Z.contDiff.contDiffAt)).add
        (r.contDiff.contDiffAt.smul (h.2.2.2.comp w Z.contDiff.contDiffAt))
    exact sv.congr_of_eventuallyEq eq
  have zero:v z=0:=by change chartBackward p (Q y) ((0:ℝ) • _+(0:ℝ) • _)=0;simp
  have res:=H.seat_ends_the_actual_moving_exponential_with_smooth_native_inputs_is_smooth_on_a_fixed_open_neighbourhood_of_a_zero_launch B v v z p base bc zero bs vs vs
  have fd:=fn (fun _=>1) (fun _=>1) contDiffAt_const contDiffAt_const zero_lt_one zero_lt_one
  exact (fd.2.2.2.1.and res).mono (fun _ h=>⟨h.1.2,h.2⟩)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.registered_original_corner_unit_material_exponential_is_smooth_in_a_fixed_open_four_dimensional_room
