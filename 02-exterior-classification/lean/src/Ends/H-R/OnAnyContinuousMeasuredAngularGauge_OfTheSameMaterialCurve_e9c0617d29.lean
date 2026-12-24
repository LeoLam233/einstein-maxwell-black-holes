import C30RSeatEndsTheTrueStationaryLogarithmOfTheOriginalMixedCountingReferenceHasTheIdenticalReciprocalPhysicalNormalCoordinatesOnEachPositiveZeroTimeGerm
import TOD6_HORIZON_GENERATOR_ORIGINAL_NORMALIZED_ACTUAL_ORBIT_R3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => RealAnglePlane
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
variable {C:Type*}[TopologicalSpace C]

def trueMaterialRadialLogCurve (f:Ω×C→M)(r:ℝ)(y:C):ℝ→M:=fun t=>f ((r*Real.exp t,r*Real.exp (-t)),y)

theorem the_two_actual_normal_writers_which_agree_on_the_positive_quadrant_have_the_same_physical_curve_germ_at_each_positive_radius_along_a_continuous_real_angle_gauge
 (f g:Ω×C→M)(y:C)(θ:C→ℝ)(cont:ContinuousAt θ y)
 (same:∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z=g z):
 ∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→trueMaterialRadialLogCurve f z.1 z.2=ᶠ[𝓝 (θ z.2)] trueMaterialRadialLogCurve g z.1 z.2:=by
 let A:=fun z:ℝ×C=>((z.1*Real.exp (θ z.2),z.1*Real.exp (-(θ z.2))),z.2)
 have ts:ContinuousAt (fun z:ℝ×C=>θ z.2) (0,y):=cont.comp continuousAt_snd
 have ct:ContinuousAt A (0,y):=((continuousAt_fst.mul (Real.continuous_exp.continuousAt.comp ts)).prodMk (continuousAt_fst.mul (Real.continuous_exp.continuousAt.comp ts.neg))).prodMk continuousAt_snd
 have az:A (0,y)=(0,y):=by simp [A]
 have toA:Tendsto A (𝓝 (0,y)) (𝓝 (0,y)):=az ▸ ct.tendsto
 filter_upwards [toA.eventually (eventually_eventually_nhds.mpr same)] with z near
 intro zp
 let path:=fun t:ℝ=>((z.1*Real.exp t,z.1*Real.exp (-t)),z.2)
 have bound:Tendsto path (𝓝 (θ z.2)) (𝓝 (A z)):=by
   change Tendsto path _ (𝓝 (path (θ z.2)))
   apply ContinuousAt.tendsto
   dsimp only [path];fun_prop
 filter_upwards [bound.eventually near] with s h
 exact h (mul_pos zp (Real.exp_pos _)) (mul_pos zp (Real.exp_pos _))

variable {S:Type*}[TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Translate an *actual* unweighted observed logarithmic velocity to the
same real representative selected by the stationary clock. Its scale is
positive. Both squared length and time orientation are retained. -/
theorem an_actual_positive_stationary_rate_transports_the_true_normal_log_velocity_and_its_future_sign_from_the_identical_unweighted_physical_curve
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ×ℝ×C→M)(f:Ω×C→M)(w:C→ℝ)(κ:ℝ)(kp:0<κ)(r:ℝ)(y:C)
 (same:J=ᶠ[𝓝 (r,(0:ℝ),y)] (fun z:ℝ×ℝ×C=>f ((z.1*Real.exp (κ*z.2.1-w z.2.2),z.1*Real.exp (-(κ*z.2.1-w z.2.2))),z.2.2)))
 (reg:MDifferentiableAt RModel STModel (trueMaterialRadialLogCurve f r y) (-w y)):
 let q:=fun t:ℝ=>J (r,t,y)
 let c:=trueMaterialRadialLogCurve f r y
 q 0=c (-w y) ∧ velocity q 0=κ • velocity c (-w y) ∧
 (H.g (c (-w y)) (velocity c (-w y)) (velocity c (-w y))<0→H.g (q 0) (velocity q 0) (velocity q 0)<0) ∧
 (FutureTimelike H.g H.timeDirection (c (-w y)) (velocity c (-w y))→FutureTimelike H.g H.timeDirection (q 0) (velocity q 0)):=by
 intro q c
 let ψ:=fun t:ℝ=>κ*t-w y
 have val:ψ 0= -w y:=by simp [ψ]
 have ej:q=ᶠ[𝓝 0]c∘ψ:=by
   let u:=fun t:ℝ=>(r,t,y)
   have st:Tendsto u (𝓝 0) (𝓝 (r,(0:ℝ),y)):= (continuous_const.prodMk (continuous_id.prodMk continuous_const)).tendsto (0:ℝ)
   exact st.eventually same
 have q0:q 0=c (-w y):=ej.self_of_nhds.trans (congrArg c val)
 have dψ:HasDerivAt ψ κ 0:=by simpa [ψ] using ((hasDerivAt_id (0:ℝ)).const_mul κ).sub_const (w y)
 have vel:velocity q 0=κ • velocity c (-w y):=by
   change mfderiv RModel STModel q 0 (1:ℝ)=_
   rw [ej.mfderiv_eq]
   have d:MDifferentiableAt RModel STModel c (ψ 0):=val ▸ reg
   exact (horizon_actual_velocity_reparametrization c ψ 0 κ d dψ).trans (congrArg (fun s:ℝ=>κ • velocity c s) val)
 have pay:H.g (c (-w y)) (velocity c (-w y)) (velocity c (-w y))<0→H.g (q 0) (velocity q 0) (velocity q 0)<0:=by
   intro sq
   rw [q0,vel]
   simpa only [map_smul,smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg kp (mul_neg_of_pos_of_neg kp sq)
 refine ⟨q0,vel,pay,?_⟩
 intro good
 refine ⟨pay good.1,?_⟩
 rw [q0,vel]
 simpa only [map_smul,smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg kp good.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_actual_normal_writers_which_agree_on_the_positive_quadrant_have_the_same_physical_curve_germ_at_each_positive_radius_along_a_continuous_real_angle_gauge
#print axioms EMClassification.C30RSeatEnds.an_actual_positive_stationary_rate_transports_the_true_normal_log_velocity_and_its_future_sign_from_the_identical_unweighted_physical_curve
