import C30RSeatEndsEveryFiniteLogarithmicStripOfTheActualDoubleNormalExponentialIsFutureTimelikeR2R4
import C30RSeatEndsOnePhysicalTangentAndJointContinuityAreRetainedWhenTheRealNormalClockIsReadThroughItsTrueOpenChart
open Set Function Filter Metric Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Uniformly on any prescribed compact real time strip, all the actual
two-legged outward geodesics exist, their endpoints remain on THIS physical
side and vary jointly continuously, and the clock curve is future timelike
for the actual spacetime derivative at every time including the endpoints. -/
theorem on_every_compact_logarithmic_time_strip_the_actual_native_double_exponential_owns_its_original_flights_joint_continuity_and_genuinely_future_timelike_clock_in_spacetime
    {H:ClassificationInput (M:=M) (S:=S)}{l:ActualS1OriginalLabel H}(A:H.ActualDoubleAxisMark l)
    (a b:OriginalCornerTransversePlane A.room.axis→ℝ)(ac:ContDiffAt ℝ ∞ a 0)(bc:ContDiffAt ℝ ∞ b 0)(ap:0<a 0)(bp:0<b 0)
    (B:Set ℝ)(compact:IsCompact B):
    let p:=l.point;let e:=extChartAt STModel p;let Y:=OriginalCornerTransversePlane A.room.axis
    let E:=ℝ×ℝ×Y;let Q:=A.room.actualAngularLipImmersion
    let k:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
    let Φ:E→M×SpaceTimeModel:=fun z:E=>(Q z.2.2,chartBackward p (Q z.2.2) (z.1 • k true z.2.2+z.2.1 • k false z.2.2))
    let Z:=fun (r:ℝ)(w:ℝ×Y)=>(r*(a w.2*Real.exp w.1),r*(b w.2*Real.exp (-w.1)),w.2)
    let F:=fun (r:ℝ)(w:ℝ×Y)=>H.actualExpBase (Φ (Z r w))
    ∀ᶠ x:ℝ×Y in 𝓝 0,0<x.1→∀t∈B,
      (∃v,H.Flight 1 (Φ (Z x.1 (t,x.2))) v) ∧ F x.1 (t,x.2)∈A.side ∧
       ContinuousAt (F x.1) (t,x.2) ∧ MDifferentiableAt RModel STModel (fun s:ℝ=>F x.1 (s,x.2)) t ∧
       FutureTimelike H.g H.timeDirection (F x.1 (t,x.2)) (mfderiv RModel STModel (fun s:ℝ=>F x.1 (s,x.2)) t (1:ℝ)):=by
  classical
  intro p e Y E Q k Φ Z F
  let J:=fun z:E=>H.actualExpBase (Φ z);let f:=e∘J
  let z₀:E:=(0,0,0)
  obtain ⟨_,raw,_,rawWin,_⟩:=A.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges.self_of_nhds (fun _=>1) (fun _=>1) contDiffAt_const contDiffAt_const zero_lt_one zero_lt_one
  have fs:ContDiffAt ℝ ∞ f z₀:=by
    dsimp only [f,J,Φ,k,Q,e,p,z₀]
    simpa only [one_smul] using raw
  have all:∀ᶠ w:E in 𝓝 z₀,(∃v,H.Flight 1 (Φ w) v) ∧ J w∈e.source:=by
    filter_upwards [rawWin] with w hw
    dsimp only [J,Φ,k,Q,e,p]
    exact ⟨by simpa only [one_smul] using hw.1,by simpa only [one_smul] using hw.2⟩
  have source:∀ᶠ w:E in 𝓝 z₀,J w∈e.source:=all.mono (fun _ h=>h.2)
  let Cost:=fun z:E=>(∃v,H.Flight 1 (Φ z) v) ∧ (∀ᶠ w:E in 𝓝 z,J w∈e.source) ∧ ContinuousAt J z
  have g:∀ᶠ z:E in 𝓝 z₀,Cost z:=by
    filter_upwards [all,eventually_eventually_nhds.mpr source,(fs.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp)] with z fl here sm
    exact ⟨fl.1,here,a_written_reading_continuous_in_one_true_chart_with_its_own_physical_source_germ_is_jointly_continuous_in_spacetime p J z here sm.continuousAt⟩
  let V:=ℝ×(ℝ×Y)
  let u:=fun w:V=>Z w.2.1 (w.1,w.2.2)
  have carry(t:ℝ):∀ᶠ w:V in 𝓝 (t,0),Cost (u w):=by
    have yc:ContinuousAt (fun w:V=>w.2.2) (t,(0:ℝ×Y)):=(continuous_snd.comp continuous_snd).continuousAt
    have aa:ContinuousAt (fun w:V=>a w.2.2) (t,(0:ℝ×Y)):=ContinuousAt.comp (f:=fun w:V=>w.2.2) (g:=a) ac.continuousAt yc
    have bb:ContinuousAt (fun w:V=>b w.2.2) (t,(0:ℝ×Y)):=ContinuousAt.comp (f:=fun w:V=>w.2.2) (g:=b) bc.continuousAt yc
    have uc:ContinuousAt u (t,(0:ℝ×Y)):=by dsimp only [u,Z];fun_prop
    have at0:u (t,0)=z₀:=by simp [u,Z,z₀]
    exact (show Tendsto u (𝓝 (t,0)) (𝓝 z₀) from at0 ▸ uc.tendsto).eventually g
  let Good:Set V:={w|Cost (u w)}
  have sub:B×ˢ({0}:Set (ℝ×Y))⊆interior Good:=by
    rintro ⟨t,x⟩ ⟨_,h⟩;have eq:x=0:=h
    subst x;exact mem_interior_iff_mem_nhds.mpr (carry t)
  obtain ⟨U,W,_,ow,BI,zw,ww⟩:=generalized_tube_lemma compact isCompact_singleton isOpen_interior sub
  have paid:∀ᶠ x:ℝ×Y in 𝓝 0,∀t∈B,Cost (Z x.1 (t,x.2)):=by
    filter_upwards [ow.eventually_mem (zw (mem_singleton _))] with x hx
    intro t ht; exact show (t,x) ∈ Good from interior_subset (ww (show (t,x)∈U×ˢW from ⟨BI ht,hx⟩))
  have vis:=each_finite_logarithmic_time_strip_of_the_true_signed_exponential_of_a_native_double_mark_has_one_common_positive_radial_angular_neighbourhood_and_a_real_future_timelike_clock_at_every_time A a b ac.continuousAt bc.continuousAt ap bp B compact
  have yp:Tendsto (Prod.snd:ℝ×Y→Y) (𝓝 0) (𝓝 0):=continuous_snd.tendsto _
  filter_upwards [paid,vis,yp.eventually ((ac.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp)),yp.eventually ((bc.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp))] with x costs old sa sb
  intro pos t tB
  let w:ℝ×Y:=(t,x.2)
  obtain ⟨actualFlight,origin,cs⟩:=costs t tB
  obtain ⟨ext,inside,velocity,test⟩:=old t tB pos
  have aa:ContinuousAt (fun w':ℝ×Y=>a w'.2) w:=ContinuousAt.comp (x:=w) (f:=fun u:ℝ×Y=>u.2) (g:=a) sa.continuousAt continuousAt_snd
  have bb:ContinuousAt (fun w':ℝ×Y=>b w'.2) w:=ContinuousAt.comp (x:=w) (f:=fun u:ℝ×Y=>u.2) (g:=b) sb.continuousAt continuousAt_snd
  have chart:ContinuousAt (Z x.1) w:=by dsimp only [Z];fun_prop
  have fc:ContinuousAt (F x.1) w:=cs.comp chart
  let c:=fun s:ℝ=>F x.1 (s,x.2)
  have tc : ContinuousAt (fun s:ℝ => (s,x.2)) t := continuousAt_id.prodMk continuousAt_const
  have path : ContinuousAt (fun s:ℝ=>Z x.1 (s,x.2)) t := ContinuousAt.comp (f:=fun s:ℝ=>(s,x.2)) (g:=Z x.1) chart tc
  have state:∀ᶠ s in 𝓝 t,c s∈e.source:=path.tendsto.eventually origin
  obtain ⟨md,v⟩:=an_actual_spacetime_curve_in_one_open_written_clock_room_has_the_same_original_velocity_as_read_back_from_its_written_derivative p c t _ state velocity
  refine ⟨actualFlight,ext,fc,md,?_⟩
  change FutureTimelike H.g H.timeDirection (c t) (mfderiv RModel STModel c t (1:ℝ))
  exact v.symm ▸ test
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.on_every_compact_logarithmic_time_strip_the_actual_native_double_exponential_owns_its_original_flights_joint_continuity_and_genuinely_future_timelike_clock_in_spacetime
