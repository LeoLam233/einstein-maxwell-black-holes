import C30RSeatEndsTheTrueSimultaneousNormalExponentialOfOneCompletedEndRespectsItsTwoActualFacesAtAllAspectRatiosAndIsTheOriginalFlightWhereTheCornerIsAttainedR3
import RAY_ACTUAL_EXP_ZERO_VELOCITY
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge ClassificationInput GeodesicPath
noncomputable section
local notation "E" => SpaceTimeModel

theorem the_actual_unit_flights_of_a_fixed_metric_spray_remain_in_each_prescribed_open_room_near_any_of_its_actual_rest_states
    (G:Cov2)(O:Set E)(p x:E)(A:ActualChartIVP G O p)(reg:RegularSpray G O)
    (hx:(x,0)∈A.domain)(N:Set E)(near:N∈𝓝 x):
    ∀ᶠ u:GeodesicState in 𝓝 (x,0),u∈A.domain ∧ u.1∈N ∧
      ∀t∈Icc (0:ℝ) 1,(A.unitArc u t).1∈N:=by
  have atRest:A.exp (x,0)=x:=A.exp_zero_velocity reg hx
  have cn:ContinuousAt A.exp (x,0):=(A.joint_regular hx).snd.continuousAt
  have h0:A.domain∩A.exp ⁻¹' N∈𝓝 (x,0):=inter_mem (A.domain_open.mem_nhds hx) (cn (atRest.symm ▸ near))
  obtain ⟨V,vsub,vo,vr⟩:=_root_.mem_nhds_iff.mp h0
  let scale:=fun z:GeodesicState×ℝ=>(z.1.1,z.2 • z.1.2)
  have sc:Continuous scale:=continuous_fst.fst.prodMk (continuous_snd.smul continuous_fst.snd)
  have inc:({((x,0):GeodesicState)}:Set GeodesicState)×ˢIcc (0:ℝ) 1⊆scale ⁻¹' V:=by
    rintro ⟨u,t⟩ ⟨hh,_⟩
    have eu:u=(x,0):=hh
    subst u
    simpa [scale] using vr
  obtain ⟨A₀,T,ao,_,at0,tin,sub⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc (vo.preimage sc) inc
  filter_upwards [ao.mem_nhds (at0 (mem_singleton ((x,0):GeodesicState))),A.domain_open.mem_nhds hx,
    (continuous_fst.continuousAt : ContinuousAt (Prod.fst : GeodesicState→E) (x,0)) near] with u hu ud un
  refine ⟨ud,un,?_⟩
  intro t ht
  have h₀:(u,t)∈scale ⁻¹' V:=sub (show (u,t)∈A₀×ˢT from ⟨hu,tin ht⟩)
  have h:(geodesicStateScale t u)∈V:=by
    change (u.1,t • u.2)∈V
    exact h₀
  obtain ⟨dt,inside⟩:=vsub h
  rw [←A.exp_radial_eq_true_unitArc reg ud ⟨(by norm_num:(-1:ℝ)≤0).trans ht.1,ht.2⟩ dt]
  exact inside

theorem two_locally_overlapping_original_completed_rooms_transport_the_same_whole_normal_flight_without_changing_either_chosen_spray
    (G F:Cov2)(O V Q:Set E)(oo:IsOpen O)(vo:IsOpen V)(qo:IsOpen Q)(sub:Q⊆O)
    (φ:E→E)(maps:MapsTo φ O V)(smooth:ContDiffOn ℝ ∞ φ O)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)(gn:∀z∈O,(G z).det<0)
    (gy:∀z i j,G z i j=G z j i)
    (fs:∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) V)(fn:∀z∈V,(F z).det<0)
    (fy:∀z i j,F z i j=F z j i)
    (iso:∀z∈Q,∀u v:E,immersionMetric F φ z u v=chartB G z u v)
    {O₀:Set E}{p q:E}(A:ActualChartIVP G O₀ p)(B:ActualChartIVP F V q)
    (u:GeodesicState)(launch:u.1∈O)(src:u∈A.domain)(dst:stateMap φ u∈B.domain)
    (side:∀t∈Ioc (0:ℝ) 1,(A.unitArc u t).1∈Q):
    φ (A.exp u)=B.exp (stateMap φ u):=by
  have Gd(z:E)(hz:z∈O):(G z).det≠0:=(gn z hz).ne
  have Fd(z:E)(hz:z∈V):(F z).det≠0:=(fn z hz).ne
  have gc(z:E)(hz:z∈O):MetricConnectionAt G z∧MetricJetAt G z:=
    horizon_written_metricConnectionAt_of_smooth_coefficients G oo gs Gd gy hz
  have fc(z:E)(hz:z∈V):MetricConnectionAt F z∧MetricJetAt F z:=
    horizon_written_metricConnectionAt_of_smooth_coefficients F vo fs Fd fy hz
  have reg:RegularWrittenMetric G O:=fun z hz=>⟨(gc z hz).2,Gd z hz,(gc z hz).1.symm⟩
  have onto(z:E)(hz:z∈Q):Surjective (fderiv ℝ φ z):=by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(fderiv ℝ φ z).toLinearMap) rfl).mp
    intro v w eq
    apply gnc_actual_nondegenerate_written_metric_detects_same_right_vector G z (Gd z (sub hz))
    intro h
    rw [←iso z hz h v,←iso z hz h w]
    exact congrArg (fun k:E=>chartB F (φ z) (fderiv ℝ φ z h) k) eq
  have con(z:E)(hz:z∈O)(hq:z∈closure Q):ConnectionMap G F φ z:=
    gnc_actual_connection_closed_side_from_same_open_metric oo qo sub smooth
      (fun t ht=>(gc t ht).1) (fun t ht=>(fc (φ t) (maps ht)).1) reg
      (fun t ht=>⟨(fc (φ t) (maps ht)).2,Fd (φ t) (maps ht)⟩) onto
      (fun t ht=>gnc_actual_nondegenerate_written_metric_detects_same_right_vector F (φ t) (Fd _ (maps (sub ht)))) iso hz hq
  have fspray:=horizon_written_spray_contDiffOn F vo fs Fd
  have regF:RegularSpray F V:=fun _ hz=>(fspray.contDiffAt ((vo.preimage continuous_fst).mem_nhds hz)).of_le (by simp)
  let c:=stateMap φ∘A.unitArc u
  have zc:(A.unitArc u 0).1∈closure Q:=by
    have z:(0:ℝ)∈closure (Ioc (0:ℝ) 1):=by rw [closure_Ioc zero_ne_one];exact ⟨le_rfl,zero_le_one⟩
    letI : NeBot (𝓝[Ioc (0:ℝ) 1] (0:ℝ)):=mem_closure_iff_nhdsWithin_neBot.mp z
    have d:ContinuousAt (fun t=>(A.unitArc u t).1) 0:=
      (A.unitArc_true src 0 ⟨by norm_num,zero_le_one⟩).2.continuousAt.fst
    have lim:Tendsto (fun t:ℝ=>(A.unitArc u t).1) (𝓝[Ioc (0:ℝ) 1] (0:ℝ)) (𝓝 (A.unitArc u 0).1):=d.continuousWithinAt
    have ev:∀ᶠ t in 𝓝[Ioc (0:ℝ) 1] (0:ℝ),(A.unitArc u t).1∈Q:=by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact side t ht
    exact mem_closure_of_tendsto lim ev
  have arc:TrueGeodesicArc F V c (Icc (0:ℝ) 1):=by
    intro t ht
    obtain ⟨zo,der⟩:=A.unitArc_true src t ⟨(by norm_num:(-1:ℝ)≤0).trans ht.1,ht.2⟩
    have zin:(A.unitArc u t).1∈O:=by
      rcases eq_or_lt_of_le ht.1 with h|h
      · subst t;simpa only [A.unitArc_zero] using launch
      · exact sub (side t ⟨h,ht.2⟩)
    have cl:(A.unitArc u t).1∈closure Q:=by
      rcases eq_or_lt_of_le ht.1 with zero|pos
      · simpa only [←zero] using zc
      · exact subset_closure (side t ⟨pos,ht.2⟩)
    have sφ:ContDiffAt ℝ (1+1) φ (A.unitArc u t).1:=(smooth.contDiffAt (oo.mem_nhds zin)).of_le (by simp)
    have d:=stateMap_jet sφ der rfl
    rw [ConnectionMap.spray (con _ zin cl)] at d
    exact ⟨maps zin,d⟩
  have start:c 0=stateMap φ u:=congrArg (stateMap φ) (A.unitArc_zero u)
  have terminal:=actual_short_exponential_reads_any_same_physical_unit_arc B regF (stateMap φ u) dst c arc start
  change B.exp (stateMap φ u)=φ ((A.unitArc u 1).1) at terminal
  rw [A.unitArc_one src] at terminal
  exact terminal.symm

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_unit_flights_of_a_fixed_metric_spray_remain_in_each_prescribed_open_room_near_any_of_its_actual_rest_states
#print axioms EMClassification.C30RSeatEnds.two_locally_overlapping_original_completed_rooms_transport_the_same_whole_normal_flight_without_changing_either_chosen_spray
