import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_SEPARATED_CORNER_LABEL_HAS_THE_FULL_SMOOTH_TWO_NORMAL_EXPONENTIAL_GERM_OF_ITS_OWN_TWO_FOOT_FIELDS_WITH_A_REAL_INVERSE_FOR_BOTH_SIGNED_AXES_AND_ALL_ANGULAR_COORDINATES_R7
import TOD6_OTHER_END_ACTUAL_C30R_THE_SIGNED_TRUE_ZERO_NORMAL_COLUMNS_IN_ONE_ACTUAL_MATERIAL_INVERSE_ROOM_AUTOMATICALLY_PAY_THE_TWO_SCALED_LOG_CLOCK_PRICES_AT_EVERY_NEARBY_BALANCED_RADIUS_AND_ALL_REAL_TIMES_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4
namespace ClassificationInput.ActualDoubleAxisMark
variable [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}
/-- The two genuine feet and their common physical lip, rather than an independently chosen
inverse room, supply the readers for the rescaled physical clock. The comparison constants
are chosen before radius or stationary push time. The chart parameter may use *any* pair
of positive smooth normal gauges at the selected true angle. -/
theorem both_of_the_own_material_normal_feet_of_a_true_corner_supply_the_uniform_scaled_clock_prices_at_all_nearby_balanced_events_and_all_real_stationary_translates
    {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)} (A:H.ActualDoubleAxisMark l):
    let p:=l.point;let e:=extChartAt STModel p
    let Y:=OriginalCornerTransversePlane A.room.axis;let E:=ℝ×ℝ×Y
    let J:=A.room.actualAngularLipImmersion
    let k:=fun b:Bool=>fun y:Y=>fderiv ℝ (e∘(A.foot b).flow) (y,0) ((0,1):Y×ℝ)
    ∀ᶠ y:Y in 𝓝 0,∀ a b:Y→ℝ,ContDiffAt ℝ ∞ a y→ContDiffAt ℝ ∞ b y→0<a y→0<b y→
      ∀κ:ℝ,0<κ→∀D0:SpaceTimeModel≃L[ℝ]E,
      let z:E:=(0,0,y)
      let B:=fun w:E=>J w.2.2
      let V:=fun w:E=>chartBackward p (B w) (w.1 • (a w.2.2 • k true w.2.2)+w.2.1 • (b w.2.2 • k false w.2.2))
      let F:=fun w:E=>H.actualExpBase (B w,V w)
      ∃I:OpenPartialHomeomorph E SpaceTimeModel,z∈I.source ∧ I.symm (e (J y))=z ∧
        (∀w,I w=e (F w)) ∧ (∀ᶠ w in 𝓝 z,(∃g,H.Flight 1 (B w,V w) g) ∧ (e.symm (I w))=F w) ∧
        ∃c>0,∃C>0,∀ᶠ x:E in 𝓝 z,∀r:ℝ,0<r→x.1=r→x.2.1=r→∀s:ℝ,
          let q:=H.flow.eval s (F x)
          let U:=fun m:M=>(I.symm (e (H.flow.eval (-s) m))).1
          let W:=fun m:M=>(I.symm (e (H.flow.eval (-s) m))).2.1
          let tm:=fun m:M=>(Real.log (U m)-Real.log (W m))/(2*κ)+s
          let rd:=fun m:M=> -(Real.log (U m)+Real.log (W m))/2
          ∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
            (∀v,L v=chartForward q q (H.framePush s (F x)
              (mfderiv 𝓘(ℝ,E) STModel (fun h:E=>F (x+h)) 0 (D0 v)))) ∧
            let T:=fderiv ℝ (actualGraphWriteOwnEndClock q L tm) 0
            let R:=fderiv ℝ (actualGraphWriteOwnEndClock q L rd) 0
            Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone q L ∧ ‖R‖≤C*‖T‖:=by
  classical
  intro p e Y E J k
  filter_upwards [A.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges,
    A.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood] with y inverse axis
  intro a b sa sb ap bp κ kp D0 z B V F
  obtain ⟨base,reg,row,flight,I,iz,_,Ieq,Iback,ivs,_,_⟩:=inverse a b sa sb ap bp
  have gi:I=e∘F:=funext Ieq
  have izero:I z=e (J y):=(Ieq z).trans (congrArg e base)
  have ivs':ContDiffAt ℝ ∞ I.symm (I z):=izero.symm ▸ ivs
  have is':ContDiffAt ℝ ∞ I z:=gi.symm ▸ reg
  have ip:I z∈e.target:=izero.symm ▸ e.map_source axis.1
  let G:=chartB (coordTensor H.g p) (e (J y))
  let ob:=writtenTime H.timeDirection p (e (J y))
  let d:=fderiv ℝ (e∘J) y
  have first:fderiv ℝ I z (1,(0,0))=a y • k true y:=by
    rw [gi,row]
    simp only [one_smul,zero_smul,map_zero,add_zero]
    rfl
  have second:fderiv ℝ I z (0,(1,0))=b y • k false y:=by
    rw [gi,row]
    simp only [one_smul,zero_smul,map_zero,zero_add,add_zero]
    rfl
  have scr(u:Y):fderiv ℝ I z (0,(0,u))=d u:=by
    rw [gi,row]
    simp only [zero_smul,zero_add]
    all_goals rfl
  have skal(t:ℝ)(v w:SpaceTimeModel):G (t • v) w=t*G v w:=congrArg (fun m:SpaceTimeModel→L[ℝ]ℝ=>m w) (G.map_smul t v)
  have skar(t:ℝ)(v w:SpaceTimeModel):G v (t • w)=t*G v w:=(G v).map_smul t w
  have kzero:G (k true y) (k true y)=0 := (axis.2.2.1 true).2.1
  have nzero:G (k false y) (k false y)=0 := (axis.2.2.1 false).2.1
  have kz(u:Y):G (d u) (k true y)=0 := (axis.2.2.1 true).2.2 u
  have nz(u:Y):G (d u) (k false y)=0 := (axis.2.2.1 false).2.2 u
  have kk:G (a y • k true y) (a y • k true y)=0:=by rw [skal,skar,kzero,mul_zero,mul_zero]
  have nn:G (b y • k false y) (b y • k false y)=0:=by rw [skal,skar,nzero,mul_zero,mul_zero]
  have kn:0<G (a y • k true y) (b y • k false y):=by
    rw [skal,skar];exact mul_pos ap (mul_pos bp axis.2.2.2.1)
  have kt:G (a y • k true y) ob<0:=by rw [skal];exact mul_neg_of_pos_of_neg ap axis.2.2.2.2.1
  have nt:0<G (b y • k false y) ob:=by rw [skal];exact mul_pos bp axis.2.2.2.2.2.1
  have ss(u:Y):G (d u) (a y • k true y)=0 ∧ G (d u) (b y • k false y)=0:=by
    constructor
    · rw [skar,kz,mul_zero]
    · rw [skar,nz,mul_zero]
  have result:=H.the_two_signed_zero_normal_columns_of_one_actual_written_inverse_supply_every_nearby_balanced_events_own_uniform_native_dual_clock_margin_and_radial_ratio_for_all_stationary_time p I z iz ip is' ivs' κ kp D0
  have price:=result (by simpa only [izero,first] using kk) (by simpa only [izero,second] using nn)
    (by simpa only [izero,first,second] using kn) (by simpa only [izero,first] using kt)
    (by simpa only [izero,second] using nt) (fun u=>by simpa only [izero,first,second,scr] using ss u)
  obtain ⟨c,cp,C,Cp,near⟩:=price
  let Z:=e.symm∘I
  have real:Z=ᶠ[𝓝 z] F:=by
    filter_upwards [flight] with w h
    exact (congrArg e.symm (Ieq w)).trans (e.left_inv h.2)
  refine ⟨I,iz,Iback,Ieq,flight.and real |>.mono (fun _ h=>⟨h.1.1,h.2⟩),c,cp,C,Cp,?_⟩
  filter_upwards [near,eventually_eventually_nhds.mpr real] with x est hx
  intro r rp ra rb s q U W tm rd
  have germ:Z=ᶠ[𝓝 x] F:=hx
  have center:Z x=F x:=germ.self_of_nhds
  have tc:Tendsto (fun h:E=>x+h) (𝓝 0) (𝓝 x):=by
    have t := (continuous_const.add continuous_id : Continuous (fun h:E=>x+h)).tendsto (0:E)
    exact (congrArg (fun w:E=>Tendsto (fun h:E=>x+h) (𝓝 0) (𝓝 w)) (add_zero x)) ▸ t
  have changeF:(fun h:E=>Z (x+h))=ᶠ[𝓝 0] fun h:E=>F (x+h):=tc.eventually germ
  have jet:=changeF.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=STModel)
  obtain ⟨L,columns,bd⟩:=est r rp ra rb s
  refine ⟨L,?_,?_⟩
  · intro v
    have col:=columns v
    change L v=chartForward (H.flow.eval s (Z x)) (H.flow.eval s (Z x)) (H.framePush s (Z x)
      (mfderiv 𝓘(ℝ,E) STModel (fun h:E=>Z (x+h)) 0 (D0 v))) at col
    let row := fun (m:M) (u:SpaceTimeModel)=>chartForward (H.flow.eval s m) (H.flow.eval s m) (H.framePush s m u)
    let vz:SpaceTimeModel:=mfderiv 𝓘(ℝ,E) STModel (fun h:E=>Z (x+h)) 0 (D0 v)
    let vf:SpaceTimeModel:=mfderiv 𝓘(ℝ,E) STModel (fun h:E=>F (x+h)) 0 (D0 v)
    have field:vz=vf:=congrArg (fun d:E→L[ℝ]SpaceTimeModel=>d (D0 v)) jet
    exact (show L v=row (Z x) vz from col).trans ((congrArg (fun m:M=>row m vz) center).trans (congrArg (row (F x)) field))
  · let Good := fun m:M=>let T:=fderiv ℝ (actualGraphWriteOwnEndClock (H.flow.eval s m) L tm) 0;let D:=fderiv ℝ (actualGraphWriteOwnEndClock (H.flow.eval s m) L rd) 0; Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone (H.flow.eval s m) L ∧ ‖D‖≤C*‖T‖
    exact Eq.mp (congrArg Good center) (show Good (Z x) from bd)
end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.both_of_the_own_material_normal_feet_of_a_true_corner_supply_the_uniform_scaled_clock_prices_at_all_nearby_balanced_events_and_all_real_stationary_translates
