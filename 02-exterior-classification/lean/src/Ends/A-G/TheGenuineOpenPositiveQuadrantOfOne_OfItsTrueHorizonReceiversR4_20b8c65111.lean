import TOD4_GRAPH_FACE_ACTUAL_SMOOTH_SYMMETRIC_SHRINK_R2
import C30RSeatEndsARegularPhysicalReturnOnlyOnThePositiveWedgeAlreadyFixesEveryTrueBalancedCoframeWordAndItsOwnFirstNormalJetAtTheMissingAngularMarkR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix TopologicalSpace Tod4 WedgeEdge Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
private theorem coincidentAtBoundary {M : Type*} [TopologicalSpace M] {S : Type*} [TopologicalSpace S] [T2Space S]
    (U O : Set M) (Oo : IsOpen O) (p : M) (pU : p∈closure U) (pO : p∈O)
    (f g : M→S) (fc : ContinuousOn f O) (gc : ContinuousOn g O) (same : EqOn f g (U∩O)) :
    f p=g p := by
  let l := 𝓝[U] p
  let _ : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp pU
  have hO : ∀ᶠ x in l,x∈O := (nhdsWithin_le_nhds : l≤𝓝 p) (Oo.eventually_mem pO)
  have hU : ∀ᶠ x in l,x∈U := self_mem_nhdsWithin
  have E : f=ᶠ[l]g := (hU.and hO).mono (fun _ h=>same h)
  have ft : Tendsto f l (𝓝 (f p)) := (fc.continuousAt (Oo.mem_nhds pO)).tendsto.mono_left nhdsWithin_le_nhds
  have gt : Tendsto g l (𝓝 (g p)) := (gc.continuousAt (Oo.mem_nhds pO)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (ft.congr' E) gt

private theorem incidentWords
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι→E) (I : List ι) (U : Set E) (uo : IsOpen U) (O : Opens E)
    (p : E) (hp : p∈O) (hu : p∈closure U)
    (f g : E→ℝ) (fs : ContDiffOn ℝ ∞ f O) (gs : ContDiffOn ℝ ∞ g O)
    (e : EqOn f g (U∩(O:Set E))) :
    actualFaceAxisWord a I f p=actualFaceAxisWord a I g p := by
  apply coincidentAtBoundary
    U (O:Set E) O.isOpen p hu hp _ _
    (actualFace_actualAxisWord_is_smooth a I O f fs).continuousOn
    (actualFace_actualAxisWord_is_smooth a I O g gs).continuousOn
  intro x hx
  exact (actualFace_axisWord_germ_congr a I (((uo.inter O.isOpen).eventually_mem hx).mono
    (fun _ hy=>e hy))).self_of_nhds

private theorem reflectionFromWords
    (G : Cov2) (O : Opens SpaceTimeModel) (p : SpaceTimeModel) (R : ℝ)
    (z : actualGraphNormalRadius p=0) (ro : closedBall p R⊆O)
    (gs : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)
    (JO : MapsTo actualFaceReflectLinear O O)
    (parity : ∀ x∈closedBall p R,actualGraphNormalRadius x=0→∀ i j (I : List Ix4),
      actualFaceAxisWord actualFaceAmbientAxis I (fun y=>G y i j) x=
      actualFaceAxisWord actualFaceAmbientAxis I (fun y=>actualGraphFaceMetricPull G y i j) x) :
    let B := actualFaceNullBlendedMetric G
    (∀ i j,ContDiffOn ℝ ∞ (fun x=>B x i j) (ball p R)) ∧
    actualGraphFaceMetricPull B=B ∧
    ∀ x∈closedBall p R,0≤x 0→0≤x 1→B x=G x := by
  intro B
  have Js (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>actualGraphFaceMetricPull G y i j) O := by
    have A : ContDiffOn ℝ ∞ (fun y=>actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*G (actualFaceReflectLinear y) i j) O :=
      contDiffOn_const.mul ((gs i j).comp actualFaceReflectLinear.contDiff.contDiffOn JO)
    apply A.congr
    intro y _
    rw [actualFaceReflectLinear_reads_same]
    rfl
  have F (x : SpaceTimeModel) (hx : x∈closedBall p R) (hx₀ : actualGraphNormalRadius x=0)
      (i j : Ix4) (I : List Ix4) :
      actualFaceAxisWord actualFaceAmbientAxis I (fun y=>G y i j-actualGraphFaceMetricPull G y i j) x=0 := by
    exact (actualFace_axisWord_sub_same_chart actualFaceAmbientAxis I _ _ O (gs i j) (Js i j) (ro hx)).trans (sub_eq_zero.mpr (parity x hx hx₀ i j I))
  refine ⟨fun i j=>?_,actualFaceNullBlendedMetric_invariant G,fun x hx a b=>?_⟩
  · have B₁ := actualFace_general_flat_switch_smooth_on_axis_ball actualFaceNullAngularSwitch
      actualFaceNullAngularSwitch_projection actualFaceNullAngularSwitch_scale actualFaceNullAngularSwitch_smoothOn_positive
      (fun y=>G y i j-actualGraphFaceMetricPull G y i j)
      O p R z ro ((gs i j).sub (Js i j)) (fun x hx h I=>F x hx h i j I)
    exact ((Js i j).mono (fun _ hx=>ro (ball_subset_closedBall hx))).add B₁
  · apply actualFaceNullBlendedMetric_same_closed_wedge G x a b
    intro h
    ext i j
    exact (sub_eq_zero.mp (F x hx h i j [])).symm


local notation "E" => SpaceTimeModel
/-- The symmetric ambient room is built from one actual positive-quadrant
return.  No spacetime point is assigned to a missing corner, and the
off-wedge smooth representative need not be stationary there. -/
theorem every_true_signed_four_tensor_with_its_actual_discrete_return_only_on_the_original_open_positive_wedge_has_a_smooth_exactly_reflection_invariant_extension_agreeing_on_the_entire_closed_physical_quadrant (G:Cov2)(O:Opens E)(p:E)(a:ℝ)(pO:p∈O)(axis:actualGraphNormalRadius p=0)(ap:1<a)
 (A:E→L[ℝ]E)(ae:∀i,A (actualFaceAmbientAxis i)=actualFaceBoostScalar a i • actualFaceAmbientAxis i)
 (af:∀x∈O,actualGraphNormalRadius x=0→A x=x)
 (sm:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)
 (returnOn:∀x∈O,actualGraphNormalRadius x=0→∀ i j,∀ᶠ z in 𝓝 x,
   0<z 0→0<z 1→G z i j=actualFaceBoostScalar a i*actualFaceBoostScalar a j*G (A z) i j):
 ∃r>0,closedBall p r⊆O ∧
 (∀i j,ContDiffOn ℝ ∞ (fun z=>actualFaceNullBlendedMetric G z i j) (ball p r)) ∧
 actualGraphFaceMetricPull (actualFaceNullBlendedMetric G)=actualFaceNullBlendedMetric G ∧
 ∀z∈closedBall p r,0≤z 0→0≤z 1→actualFaceNullBlendedMetric G z=G z:=by
 classical
 let U:=O ⊓ (⟨actualFaceReflectLinear ⁻¹' O,O.isOpen.preimage actualFaceReflectLinear.continuous⟩:Opens E)
 have pU:p∈U:=⟨pO,by change actualFaceReflectLinear p∈O;rwa [actualFaceReflectLinear_fixes_axis p axis]⟩
 have rev:MapsTo actualFaceReflectLinear U U:=by
   intro x hx
   refine ⟨hx.2,?_⟩;change actualFaceReflectLinear (actualFaceReflectLinear x)∈O
   rw [actualFaceReflectLinear_involutive];exact hx.1
 obtain ⟨r,rp,rb⟩:=Metric.isOpen_iff.mp U.isOpen p pU
 have b:closedBall p (r/2)⊆U:=(closedBall_subset_ball (half_lt_self rp)).trans rb
 refine ⟨r/2,half_pos rp,fun z hz=>(b hz).1,reflectionFromWords G U p (r/2) axis b
   (fun i j=>(sm i j).mono (fun z hz=>hz.1)) rev ?_⟩
 intro x hx zero i j I
 have xo:x∈O:=(b hx).1
 obtain ⟨room,subset,op,mem⟩:=_root_.mem_nhds_iff.mp (returnOn x xo zero i j)
 let pos: Set E:=room∩{z:E|0<z 0∧0<z 1}
 have po:IsOpen pos:=op.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
 have fixed:=actualFaceReflectLinear_fixes_axis x zero
 have xx (n:Ix4)(h:actualGraphFaceMetricSign n=(-1:ℝ)):x n=0:=by
   have h':=congrArg (fun k:E=>k n) fixed
   change actualFaceReflectLinear x n=x n at h'
   rw [actualFaceReflectLinear_slot,h] at h';linarith
 have near:x∈closure pos:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room room op x mem (xx 0 rfl).ge (xx 1 rfl).ge
 -- Only the selected pair i,j needs the germ on this particular room.
 let V:Opens E:=⟨(O:Set E)∩A ⁻¹' (O:Set E),O.isOpen.inter (O.isOpen.preimage A.continuous)⟩
 have fx:=af x xo zero
 have bx:A x∈O:=fx.symm ▸ xo
 have vx:x∈V:=⟨xo,bx⟩
 let f:=fun z:E=>G z i j
 let c:=actualFaceBoostScalar a i*actualFaceBoostScalar a j
 let h:=fun z:E=>c*f (A z)
 have fs:ContDiffOn ℝ ∞ f V:=(sm i j).mono inter_subset_left
 have hs:ContDiffOn ℝ ∞ h V:=contDiffOn_const.mul ((sm i j).comp A.contDiff.contDiffOn (fun _ hy=>hy.2))
 have eq:EqOn f h (pos∩(V:Set E)):=fun z hz=>subset hz.1.1 hz.1.2.1 hz.1.2.2
 have same:=incidentWords actualFaceAmbientAxis I pos po V x vx near f h fs hs eq
 have sc:=actualFace_axisWord_scaling_diagonal actualFaceAmbientAxis I f c A (actualFaceBoostScalar a) ae O (sm i j) bx
 have inv:actualFaceAxisWord actualFaceAmbientAxis I f x=((i::j::I).map (actualFaceBoostScalar a)).prod*actualFaceAxisWord actualFaceAmbientAxis I f x:=by
   have L:=same.trans sc
   change actualFaceAxisWord actualFaceAmbientAxis I f x = c * (I.map (actualFaceBoostScalar a)).prod * actualFaceAxisWord actualFaceAmbientAxis I f (A x) at L
   rw [fx] at L
   simpa only [c,List.map_cons,List.prod_cons,mul_assoc] using L
 have parity:=actualFace_boost_invariant_coefficient_even a _ ap (i::j::I) inv
 let J:=actualFaceReflectLinear
 have jx:J x=x:=fixed
 have jO:J x∈O:=jx.symm ▸ xo
 have val:(fun z=>actualGraphFaceMetricPull G z i j)=(fun z=>actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*f (J z)):=by
   funext z;rw [show J z=actualGraphSpacetimeFaceReflect z from actualFaceReflectLinear_reads_same z];rfl
 have W:=actualFace_axisWord_scaling_diagonal actualFaceAmbientAxis I f (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j) J actualGraphFaceMetricSign actualFaceReflectLinear_axis O (sm i j) jO
 change actualFaceAxisWord actualFaceAmbientAxis I (fun z=>actualGraphFaceMetricSign i*actualGraphFaceMetricSign j * f (J z)) x = actualGraphFaceMetricSign i * actualGraphFaceMetricSign j * (I.map actualGraphFaceMetricSign).prod * actualFaceAxisWord actualFaceAmbientAxis I f (J x) at W
 rw [jx] at W
 rw [val,W]
 simpa only [List.map_cons,List.prod_cons,mul_assoc,f] using parity
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_true_signed_four_tensor_with_its_actual_discrete_return_only_on_the_original_open_positive_wedge_has_a_smooth_exactly_reflection_invariant_extension_agreeing_on_the_entire_closed_physical_quadrant
