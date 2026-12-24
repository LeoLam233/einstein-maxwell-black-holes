import TOD6_OTHER_END_ACTUAL_C30R_AT_EACH_GENUINE_SEPARATED_DOUBLE_LABEL_THE_TWO_REGISTERED_NORMAL_FOOT_FLOWS_AND_THE_SAME_LIP_OWN_A_SMOOTH_FOUR_COLUMN_ISOMORPHISM_THROUGHOUT_ONE_ACTUAL_ANGULAR_NEIGHBOURHOOD_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_OUTWARD_NULL_EXPONENTIAL_FROM_THE_ACTUAL_ONE_SHEET_CLOCK_LEVEL_HAS_A_GENUINE_FOUR_DIMENSIONAL_SMOOTH_INVERSE_AT_EACH_ATTAINED_ZERO_RADIUS_EVENT_R2
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_FIRST_EXPONENTIAL_AND_ITS_OWN_PARALLEL_NULL_INITIAL_VELOCITY_HAVE_A_JOINTLY_SMOOTH_ORIGINAL_CHART_READING_TO_EVERY_ORDER_AT_ONCE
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

namespace ClassificationInput.ActualDoubleAxisMark
variable [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}

/-- The inverse here reads the genuine original Exp, not a separately supplied
coordinate embedding. Both smoothly rescaled physical null legs can be chosen
after the marked corner; the radius and the angular coordinates in this inverse
are consequently the coordinates of the rescaled real normal family. -/
theorem the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges
    {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)} (A:H.ActualDoubleAxisMark l):
    let p:=l.point;let e:=extChartAt STModel p
    let Y:=OriginalCornerTransversePlane A.room.axis;let E:=ℝ×ℝ×Y
    let Q:=A.room.actualAngularLipImmersion
    let k:=fun b:Bool=>fun y:Y=>fderiv ℝ (e∘(A.foot b).flow) (y,0) ((0,1):Y×ℝ)
    ∀ᶠ y:Y in 𝓝 0,∀ a b:Y→ℝ,ContDiffAt ℝ ∞ a y→ContDiffAt ℝ ∞ b y→0<a y→0<b y→
      let z:E:=(0,0,y)
      let Z:=fun w:E=>Q w.2.2
      let v:=fun w:E=>chartBackward p (Z w) (w.1 • (a w.2.2 • k true w.2.2)+w.2.1 • (b w.2.2 • k false w.2.2))
      let F:=fun w:E=>H.actualExpBase (Z w,v w)
      let f:=e ∘ F
      F z=Q y ∧ ContDiffAt ℝ ∞ f z ∧
      (∀w:E,fderiv ℝ f z w=w.1 • (a y • k true y)+w.2.1 • (b y • k false y)+fderiv ℝ (e∘Q) y w.2.2) ∧
      (∀ᶠ w in 𝓝 z,(∃g,H.Flight 1 (Z w,v w) g) ∧ F w∈e.source) ∧
      ∃I:OpenPartialHomeomorph E SpaceTimeModel,z∈I.source ∧ e (Q y)∈I.target ∧
        (∀w,I w=f w)∧I.symm (e (Q y))=z∧ContDiffAt ℝ ∞ I.symm (e (Q y))∧
        (∀ᶠ w in 𝓝 z,I.symm (f w)=w)∧∀ᶠ x in 𝓝 (e (Q y)),f (I.symm x)=x:=by
  classical
  intro p e Y E Q k
  let v₀:Y→L[ℝ]Y×ℝ:=ContinuousLinearMap.inl ℝ Y ℝ
  have v0:v₀ 0=0:=map_zero _
  have vt:Tendsto v₀ (𝓝 0) (𝓝 (0:Y×ℝ)):=v0 ▸ v₀.continuous.tendsto 0
  have qc:∀ᶠ y:Y in 𝓝 0,ContinuousAt Q y:=by
    have same:Q=ᶠ[𝓝 (0:Y)] (A.foot true).flow∘v₀:=(A.foot true).lip.mono (fun y h=>h.symm)
    filter_upwards [eventually_eventually_nhds.mpr same,vt.eventually (A.foot true).flow_smooth] with y eq sm
    have nearY:Q=ᶠ[𝓝 y] (A.foot true).flow ∘ (v₀:Y→Y×ℝ):=eq
    have cY:ContinuousAt ((A.foot true).flow ∘ (v₀:Y→Y×ℝ)) y:=
      sm.continuousAt.comp v₀.continuous.continuousAt
    change Tendsto Q (𝓝 y) (𝓝 (Q y))
    rw [nearY.self_of_nhds]
    exact (tendsto_congr' nearY).mpr cY.tendsto
  filter_upwards [A.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood,qc] with y frame cy
  intro a b sa sb ap bp z Z v F f
  let V:E→L[ℝ]Y:=(ContinuousLinearMap.snd ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y))
  let P:E→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)
  let R:E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y))
  let J:=e∘Q
  let D:=fderiv ℝ J y
  let K:=fun u:Y=>a u • k true u;let N:=fun u:Y=>b u • k false u
  let W:E→L[ℝ]SpaceTimeModel:=P.smulRight (K y)+R.smulRight (N y)
  have src:Q y∈e.source:=frame.1
  have cv:ContinuousAt Z z:=by
    change ContinuousAt (Q∘(V:E→Y)) z
    have hq:ContinuousAt Q (V z):=cy
    exact hq.comp (show ContinuousAt (V:E→Y) z from V.continuous.continuousAt)
  have bs:ContDiffAt ℝ ∞ (e∘Z) z:=by
    have written:ContDiffAt ℝ ∞ J (V z):=frame.2.1
    change ContDiffAt ℝ ∞ (J∘(V:E→Y)) z
    exact written.comp z V.contDiff.contDiffAt
  have ks:ContDiffAt ℝ ∞ K y:=sa.smul ((frame.2.2.1 true).1)
  have ns:ContDiffAt ℝ ∞ N y:=sb.smul ((frame.2.2.1 false).1)
  let vW:=fun w:E=>w.1 • K (V w)+w.2.1 • N (V w)
  have write: (fun w:E=>chartForward p (Z w) (v w))=ᶠ[𝓝 z] vW:=by
    filter_upwards [cv.tendsto.eventually ((isOpen_extChartAt_source p).eventually_mem src)] with w hw
    exact chartForward_backward p (Z w) hw _
  have kre:ContDiffAt ℝ ∞ (K∘V) z:=ks.comp z V.contDiff.contDiffAt
  have nre:ContDiffAt ℝ ∞ (N∘V) z:=ns.comp z V.contDiff.contDiffAt
  have vs:ContDiffAt ℝ ∞ (fun w:E=>chartForward p (Z w) (v w)) z:=
    ((P.contDiff.contDiffAt.smul kre).add (R.contDiff.contDiffAt.smul nre)).congr_of_eventuallyEq write
  have zv:v z=0:=by change chartBackward p (Q y) ((0:ℝ) • K y+(0:ℝ) • N y)=0;rw [zero_smul,zero_smul,add_zero,map_zero]
  have zero:F z=Q y:=by change H.actualExpBase (Q y,v z)=Q y;rw [zv];exact congrArg Prod.fst (H.actualExpPhase_zero_launch _)
  have f0:f z=e (Q y):=congrArg e zero
  have derivB:HasFDerivAt (fun w:E=>e (Z w)) (D.comp V) z:=by
    have dj:HasFDerivAt J D (V z):=(show ContDiffAt ℝ ∞ J (V z) from frame.2.1).differentiableAt (by simp) |>.hasFDerivAt
    change HasFDerivAt (J ∘ (V:E→Y)) (D.comp V) z
    exact dj.comp z V.hasFDerivAt
  have derivV:HasFDerivAt (fun w:E=>chartForward p (Z w) (v w)) W z:=by
    have k':=horizon_actual_tube_zero_height_velocity_jet P.hasFDerivAt (kre.differentiableAt (by simp)).hasFDerivAt (show P z=0 from rfl)
    have n':=horizon_actual_tube_zero_height_velocity_jet R.hasFDerivAt (nre.differentiableAt (by simp)).hasFDerivAt (show R z=0 from rfl)
    exact (k'.add n').congr_of_eventuallyEq write
  have ef:=H.other_end_actual_original_moving_zero_launch_differential_is_the_true_base_plus_direction Z v z p src cv zv (D.comp V) W derivB derivV
  let zer:=fun w:E=>(0:TVec (Z w))
  have zs:ContDiffAt ℝ ∞ (fun w:E=>chartForward p (Z w) (zer w)) z:=by simp only [zer,map_zero];exact contDiffAt_const
  obtain ⟨phase,regs⟩:=H.other_end_actual_moving_physical_base_and_radially_parallel_generator_have_an_infinite_order_native_chart_germ Z v zer z p src cv zv bs vs zs
  have fs:ContDiffAt ℝ ∞ f z:=regs.fst
  obtain ⟨IV⟩:=actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target (isOpen_extChartAt_target p) (Subset.refl _) (e (Z z)) (e.map_source src)
  have iv:phaseIn p (Z z,v z)∈IV.domain:=by
    change (e (Z z),chartForward p (Z z) (v z))∈IV.domain
    rw [zv,map_zero]
    exact IV.domain_mem
  have inRoom:=H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase Z v z p src cv vs.continuousAt IV iv
  have all(w:E):fderiv ℝ f z w=w.1 • (K y)+w.2.1 • (N y)+D w.2.2:=by
    rw [show f=(fun w:E=>e (H.actualExpBase (Z w,v w))) from rfl,ef.fderiv]
    change D w.2.2+(w.1 • K y+w.2.1 • N y)=_
    abel
  let L:E→L[ℝ]SpaceTimeModel:=P.smulRight (k true y)+R.smulRight (k false y)+D.comp V
  have old:Bijective L:=frame.2.2.2.2.2.2
  let Θ:=fun w:E=>(w.1*(a y),w.2.1*(b y),w.2.2)
  have scale:Bijective Θ:=by
    constructor
    · rintro ⟨s,t,u⟩ ⟨s',t',u'⟩ eq
      have ueq:u=u':=congrArg (fun w:E=>w.2.2) eq
      have eq₁:s*a y=s'*a y:=congrArg (fun w:E=>w.1) eq
      have eq₂:t*b y=t'*b y:=congrArg (fun w:E=>w.2.1) eq
      exact Prod.ext (mul_right_cancel₀ ap.ne' eq₁) (Prod.ext (mul_right_cancel₀ bp.ne' eq₂) ueq)
    · rintro ⟨s,t,u⟩
      refine ⟨(s/(a y),t/(b y),u),?_⟩
      change (s/a y*a y,t/b y*b y,u)=(s,t,u)
      rw [div_mul_cancel₀ _ ap.ne',div_mul_cancel₀ _ bp.ne']
  have real:(fderiv ℝ f z:E→SpaceTimeModel)=L∘Θ:=by
    funext w
    rw [all]
    change w.1 • (a y • k true y)+w.2.1 • (b y • k false y)+D w.2.2=
      (w.1*a y) • k true y+(w.2.1*b y) • k false y+D w.2.2
    rw [smul_smul,smul_smul]
  have bij:Bijective (fderiv ℝ f z):=by rw [real];exact old.comp scale
  let G:E≃L[ℝ]SpaceTimeModel:=(LinearEquiv.ofBijective (fderiv ℝ f z).toLinearMap bij).toContinuousLinearEquiv
  have eq:G.toContinuousLinearMap=fderiv ℝ f z:=ContinuousLinearMap.ext (fun _=>rfl)
  have fd:HasFDerivAt f G.toContinuousLinearMap z:=eq.symm ▸ (fs.differentiableAt (by simp)).hasFDerivAt
  let I:=fs.toOpenPartialHomeomorph f fd (by simp)
  have ix:z∈I.source:=fs.mem_toOpenPartialHomeomorph_source fd (by simp)
  have iy:f z∈I.target:=fs.image_mem_toOpenPartialHomeomorph_target fd (by simp)
  have ins:ContDiffAt ℝ ∞ I.symm (f z):=fs.to_localInverse fd (by simp)
  refine ⟨zero,fs,all,?_,I,ix,f0 ▸ iy,fun _=>rfl,f0 ▸ I.left_inv ix,f0 ▸ ins,?_,?_⟩
  · filter_upwards [phase,inRoom] with w flight room
    obtain ⟨s,hs⟩:=flight.1
    exact ⟨⟨_,by norm_num,Prod.fst∘s,congrArg Prod.fst hs.1,congrArg Prod.fst hs.2.1,fun t ht=>(hs.2.2 t ht).geo⟩,room.1⟩
  · filter_upwards [I.open_source.eventually_mem ix] with w hw;exact I.left_inv hw
  · filter_upwards [I.open_target.eventually_mem (f0 ▸ iy)] with w hw;exact I.right_inv hw
end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges
