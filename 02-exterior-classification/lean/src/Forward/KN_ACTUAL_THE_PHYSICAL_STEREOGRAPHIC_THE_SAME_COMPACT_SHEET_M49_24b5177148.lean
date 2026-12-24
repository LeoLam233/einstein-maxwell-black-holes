import TOD2_FORWARD_KN_ACTUAL_EACH_CONVEX_HORIZON_ROOM_CONSTRUCTS_ITS_OWN_SMOOTH_AREA_PRIMITIVE_DIRECTLY_FROM_THE_NONROUND_METRIC_AND_ITS_KILLING_SHIFT_M47
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_ORIGINAL_ANGULAR_CHART_POTENTIALS_WITH_ONE_CONNECTED_OVERLAP_HAVE_A_TRUE_EXTREMUM_ON_THE_COMPACT_HORIZON_SHEET_M46

/-! A compact genuine angular sheet represented by two stereographic
rooms: the chart differential of a single physical area contraction
already supplies transition constants. No primitive, extremum or zero
of the Killing field is input. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
local notation "A₂" => EuclideanSpace ℝ (Fin 2)

theorem kn_actual_same_true_angular_differential_has_constant_difference_on_a_neighborhood_in_the_plane
    (O:Set A₂) (op:IsOpen O) (f g:A₂→ℝ) (D:A₂→A₂→L[ℝ]ℝ)
    (fd:∀z∈O,HasFDerivAt f (D z) z) (gd:∀z∈O,HasFDerivAt g (D z) z) (x:A₂) (hx:x∈O):
    (fun z=>f z-g z)=ᶠ[𝓝 x](fun _=>f x-g x):=by
  obtain ⟨r,hr,ball⟩:=Metric.isOpen_iff.mp op x hx
  let h:=fun z=>f z-g z
  have d (z:A₂) (hz:z∈Metric.ball x r):HasFDerivAt h (0:A₂→L[ℝ]ℝ) z:=by
    have hh:HasFDerivAt h (D z-D z) z:=(fd z (ball hz)).sub (gd z (ball hz))
    rwa [sub_self] at hh
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have bound (z:A₂) (hz:z∈Metric.ball x r):‖fderiv ℝ h z-(0:A₂→L[ℝ]ℝ)‖≤0:=by rw [(d z hz).fderiv,sub_zero,norm_zero]
  have eq:=(convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz=>(d z hz).differentiableAt) bound (Metric.mem_ball_self hr) hy
  have val:‖h y-h x‖≤0:=by simpa using eq
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm val (norm_nonneg _)))

theorem kn_actual_two_stereographic_charts_of_the_same_genuine_compact_horizon_angular_sheet_have_a_true_Killing_zero_from_its_metric_and_physical_field
    {B:Type*} [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    (e h:OpenPartialHomeomorph B A₂) (cover:∀x:B,x∈e.source∨x∈h.source)
    (inter:(e.source∩h.source).Nonempty) (conn:IsPreconnected (e.source∩h.source))
    (ec:Convex ℝ e.target) (hc:Convex ℝ h.target)
    (L:KNActualHorizonAngularKillingRoom e.target) (R:KNActualHorizonAngularKillingRoom h.target)
    (transition:∀z∈e.target,e.symm z∈h.source→∃J:A₂→L[ℝ]A₂,
      HasFDerivAt (h∘e.symm) J z ∧ knActualHorizonRoomAreaCovector L z=
        (knActualHorizonRoomAreaCovector R (h (e.symm z))).comp J):
    ∃x:B,(x∈e.source∧L.u (e x)=0∧L.v (e x)=0)∨(x∈h.source∧R.u (h x)=0∧R.v (h x)=0):=by
  obtain ⟨f,fd⟩:=kn_actual_the_measured_nonround_metric_and_its_own_angular_Killing_field_construct_a_genuine_area_potential_in_their_original_convex_room e.open_target ec L
  obtain ⟨g,gd⟩:=kn_actual_the_measured_nonround_metric_and_its_own_angular_Killing_field_construct_a_genuine_area_potential_in_their_original_convex_room h.open_target hc R
  let O:=e.target∩e.symm ⁻¹' h.source
  have oo:IsOpen O:=e.continuousOn_symm.isOpen_inter_preimage e.open_target h.open_source
  have same (z:A₂) (hz:z∈O):
      HasFDerivAt (g∘(h∘e.symm)) (knActualHorizonRoomAreaCovector L z) z:=by
    obtain ⟨J,s,j⟩:=transition z hz.1 hz.2
    rw [j]
    exact (gd (h (e.symm z)) (h.map_source hz.2)).comp z s
  have germ (x:B) (hx:x∈e.source∩h.source):
      (fun z=> (f∘e) z-(g∘h) z)=ᶠ[𝓝 x](fun _=>(f∘e) x-(g∘h) x):=by
    have ez:e x∈O:=⟨e.map_source hx.1,by change e.symm (e x)∈h.source;simpa only [e.left_inv hx.1] using hx.2⟩
    have diff:=kn_actual_same_true_angular_differential_has_constant_difference_on_a_neighborhood_in_the_plane O oo f (g∘(h∘e.symm)) _ (fun z hz=>fd z hz.1) same (e x) ez
    have pulled:=diff.comp_tendsto (e.continuousOn.continuousAt (e.open_source.mem_nhds hx.1))
    filter_upwards [pulled,e.open_source.eventually_mem hx.1] with y eq hy
    simpa only [Function.comp_apply,e.left_inv hy,e.left_inv hx.1] using eq
  have fc:ContinuousOn f e.target:=fun z hz=>(fd z hz).continuousAt.continuousWithinAt
  have gc:ContinuousOn g h.target:=fun z hz=>(gd z hz).continuousAt.continuousWithinAt
  have ef:ContinuousOn (f∘e) e.source:=fc.comp e.continuousOn e.mapsTo
  have hg:ContinuousOn (g∘h) h.source:=gc.comp h.continuousOn h.mapsTo
  obtain ⟨_,_,_,_,_,x,xmax⟩:=
    kn_actual_two_original_angular_potentials_glue_on_one_connected_overlap_and_attain_a_true_local_maximum_in_at_least_one_room
      e.source h.source e.open_source h.open_source cover inter conn (f∘e) (g∘h) ef hg germ
  have transfer (k:OpenPartialHomeomorph B A₂) (a:A₂→ℝ) (hx:x∈k.source) (mx:IsLocalMax (a∘k) x):
      IsLocalMax a (k x):=by
    have kt:k x∈k.target:=k.map_source hx
    have lim: Tendsto k.symm (𝓝 (k x)) (𝓝 x):=by
      simpa only [k.left_inv hx] using (k.continuousOn_symm.continuousAt (k.open_target.mem_nhds kt)).tendsto
    filter_upwards [lim.eventually mx,k.open_target.eventually_mem kt] with z hz hzt
    simpa only [Function.comp_apply,k.right_inv hzt] using hz
  have er {U:Set A₂} (K:KNActualHorizonAngularKillingRoom U) (a:A₂→ℝ) (z:A₂) (hz:z∈U)
      (d:HasFDerivAt a (knActualHorizonRoomAreaCovector K z) z) (m:IsLocalMax a z):K.u z=0∧K.v z=0:=by
    have pos:0<knActualHorizonRoomArea K z:=Real.sqrt_pos.mpr (by simpa only [pow_two] using K.good z hz)
    exact kn_actual_a_true_extremum_of_the_native_angular_area_primitive_annihilates_both_components_of_the_actual_Killing_field a z _ _ _ pos d m
  refine ⟨x,?_⟩
  rcases xmax with ⟨s,m⟩|⟨s,m⟩
  · exact Or.inl ⟨s,er L f (e x) (e.map_source s) (fd _ (e.map_source s)) (transfer e f s m)⟩
  · exact Or.inr ⟨s,er R g (h x) (h.map_source s) (gd _ (h.map_source s)) (transfer h g s m)⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_two_stereographic_charts_of_the_same_genuine_compact_horizon_angular_sheet_have_a_true_Killing_zero_from_its_metric_and_physical_field
