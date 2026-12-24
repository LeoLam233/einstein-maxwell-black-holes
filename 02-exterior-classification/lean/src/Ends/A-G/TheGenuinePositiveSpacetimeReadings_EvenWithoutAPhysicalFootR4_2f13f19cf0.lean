import C30RSeatEndsEveryNearbyEntireUnitNormalFlightOfTheChosenActualCompletedRoomRemainsInAnyOriginalOverlapAroundItsRestAndIsTransportedByItsGenuineLocalIsometryR3
import C30RSeatEndsTwoOriginalSignedChartRoomsOfTheSameCompletedPhysicalArmIdentifyTheirGenuineSimultaneousNormalExponentialFlightsByOnlyTheOriginalAngularRelabellingR2
import C30RSeatEndsBothOriginalFieldsOnAMovingCompletedArmAgreeUpToTheClosedCornerByTheirTruePositiveWedgeWithoutAnyOriginalSpacetimePointAtAnOmittedOriginR4
import C30RSeatEndsTheTrueSimultaneousNormalExponentialOfOneCompletedEndRespectsItsTwoActualFacesAtAllAspectRatiosAndIsTheOriginalFlightWhereTheCornerIsAttainedR3
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge GeodesicPath ClassificationInput Tod3.RestHarmonic Tod4
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]

/-- The extension metric outside the quadrant, or absence of an original
spacetime point at its vertex, does not affect this compatibility. Only
physical fields of the SAME positive arm and its original time map are used
on the open overlap; the conclusion is equality of the (generally nonlinear)
joint normal exponential flights, not only of their first derivatives. -/
theorem simultaneous_normal_flights_on_a_common_local_original_overlap_of_two_fixed_completed_rooms_of_the_same_physical_arm
    {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S))(κ s t:ℝ)(P:ℝ→C→C)(x y:C)(old new:E→M)
    (G F G' F':Cov2)(O V:Set E)(oo:IsOpen O)(vo:IsOpen V)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O ∧ ContDiffOn ℝ ∞ (fun z=>F z i j) O)
    (gs':∀i j,ContDiffOn ℝ ∞ (fun z=>G' z i j) V ∧ ContDiffOn ℝ ∞ (fun z=>F' z i j) V)
    (det:∀z∈O,(G z).det<0)(det':∀z∈V,(G' z).det<0)
    (sym:∀z i j,G z i j=G z j i)(sym':∀z i j,G' z i j=G' z j i):
    let φ:=originalGaussianMovingArmChange κ s P x y
    MapsTo φ O V→ContDiffOn ℝ ∞ φ O→
    (∀z∈O,0<z 0→0<z 1→PhysicalRegularAt old (φ z) ∧ PhysicalRegularAt new z)→
    (∀z∈O,0<z 0→0<z 1→ old (φ z)=H.flow.eval t (new z))→
    (∀z∈O,0<z 0→0<z 1→G' (φ z)=restMassActualNativeSpacetimeTensorPull old H.g (φ z) ∧
        F' (φ z)=restMassActualNativeSpacetimeTensorPull old H.F (φ z) ∧
        G z=restMassActualNativeSpacetimeTensorPull new H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull new H.F z)→
    ∀{O₀:Set E}(p q:E)(A:ActualChartIVP G O₀ p)(B:ActualChartIVP G' V q)(z:E),
      let u:GeodesicState:=(actualCornerFootPart z,actualCornerTwoNormalPart z)
      let w:GeodesicState:=(actualCornerFootPart (φ z),actualCornerTwoNormalPart (φ z))
      u.1∈O→u∈A.domain→w∈B.domain→
      (∀t∈Ioc (0:ℝ) 1,(A.unitArc u t).1∈O ∧ 0<(A.unitArc u t).1 0 ∧ 0<(A.unitArc u t).1 1)→
        φ (A.exp u)=B.exp w:=by
  intro φ maps sm reg adv raw O₀ p q A B z u w base src dst arc
  let Q:=O∩{k:E|0<k 0 ∧ 0<k 1}
  have qo:IsOpen Q:=oo.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
  have sd(z:E)(hz:z∈O):ContDiffAt ℝ ∞ φ z:=sm.contDiffAt (oo.mem_nhds hz)
  have eq:stateMap φ u=w:=the_two_normal_initial_data_of_the_actual_completed_Gaussian_arm_have_the_literal_same_state_after_the_original_angular_chart_change κ s P x y z ((sd _ base).differentiableAt (by decide))
  have iso(k:E)(hk:k∈Q)(v w:E):immersionMetric G' φ k v w=chartB G k v w:=by
    have h:=the_same_true_stationary_quadrant_identification_transports_both_completed_physical_tensors_to_the_entire_closed_corner_without_placing_its_origin_in_M H t O oo old new φ G' F' G F reg adv raw sd k hk.1 hk.2.1.le hk.2.2.le
      (fun i j=>⟨((gs' i j).1.contDiffAt (vo.mem_nhds (maps hk.1))).continuousAt,((gs' i j).2.contDiffAt (vo.mem_nhds (maps hk.1))).continuousAt⟩)
      (fun i j=>⟨((gs i j).1.contDiffAt (oo.mem_nhds hk.1)).continuousAt,((gs i j).2.contDiffAt (oo.mem_nhds hk.1)).continuousAt⟩)
    exact (h v w).1
  exact (two_locally_overlapping_original_completed_rooms_transport_the_same_whole_normal_flight_without_changing_either_chosen_spray G G' O V Q oo vo qo inter_subset_left φ maps sm (fun i j=>(gs i j).1) det sym (fun i j=>(gs' i j).1) det' sym' iso A B u base src (eq.symm ▸ dst) arc).trans (congrArg B.exp eq)

/-- The four-dimensional writer on the ORIGINAL angular germ. -/
def actualArmSpacetimeRead {M:Type*} (J:ℝ→ℝ×C→M)(κ:ℝ)(x:C)(z:E):M:=
  J (κ*z 0*z 1/2) (Real.log (z 0)/κ,(chartAt Ω x).symm (z 2,z 3))

/-- At an arbitrary common angular vertex, not merely the center used to
choose either IVP, the two *fixed* physical arm charts have the same
germ on the full open quadrant. The metrics need not match on either
other quadrant; neither chart is extended into physical M at the vertex. -/
theorem any_two_chosen_actual_arm_writers_on_overlapping_native_angular_rooms_have_one_and_the_same_physical_normal_flight_on_the_entire_open_quadrant_near_each_common_rest
    {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S](H:ClassificationInput (M:=M) (S:=S))
    (κ:ℝ)(J:ℝ→ℝ×C→M)(i j:C)(G F G' F':Cov2)(O V:Set E)(oo:IsOpen O)(vo:IsOpen V)
    (gs:∀a b,ContDiffOn ℝ ∞ (fun z=>G z a b) O ∧ ContDiffOn ℝ ∞ (fun z=>F z a b) O)
    (gs':∀a b,ContDiffOn ℝ ∞ (fun z=>G' z a b) V ∧ ContDiffOn ℝ ∞ (fun z=>F' z a b) V)
    (det:∀z∈O,(G z).det<0)(det':∀z∈V,(G' z).det<0)
    (sym:∀z a b,G z a b=G z b a)(sym':∀z a b,G' z a b=G' z b a)
    (p q:E)(A:ActualChartIVP G O p)(B:ActualChartIVP G' V q):
    let X:=actualArmSpacetimeRead J κ i;let Y:=actualArmSpacetimeRead J κ j
    let φ:=originalGaussianMovingArmChange κ 0 (fun _ y=>y) i j
    let N:=actualCornerTwoNormalPart;let b:=actualCornerFootPart
    let u:=fun z:E=>(b z,N z)
    (∀z∈O,0<z 0→0<z 1→PhysicalRegularAt X z ∧ G z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull X H.F z)→
    (∀z∈V,0<z 0→0<z 1→PhysicalRegularAt Y z ∧ G' z=restMassActualNativeSpacetimeTensorPull Y H.g z ∧ F' z=restMassActualNativeSpacetimeTensorPull Y H.F z)→
    ∀s:E,s 0=0→s 1=0→s∈O→φ s∈V→(s 2,s 3)∈(chartAt Ω i).target→(chartAt Ω i).symm (s 2,s 3)∈(chartAt Ω j).source→
      u s∈A.domain→u (φ s)∈B.domain→
      (∀ᶠ z in 𝓝 s,0<z 0→0<z 1→∀t∈Ioc (0:ℝ) 1,0<(A.unitArc (u z) t).1 0 ∧ 0<(A.unitArc (u z) t).1 1)→
      ∀ᶠ z in 𝓝 s,0<z 0→0<z 1→
        φ (A.exp (u z))=B.exp (u (φ z)) ∧ X (A.exp (u z))=Y (B.exp (u (φ z))):=by
  intro X Y φ N b u gh fh s sa sb so sv si sj da db side
  let θ:=fun z:E=>(z 2,z 3)
  have θc:Continuous θ:=(axisRead 2).continuous.prodMk (axisRead 3).continuous
  let a:=chartAt Ω i;let c:=chartAt Ω j
  have ang:∀ᶠ z in 𝓝 s,θ z∈a.target ∧ a.symm (θ z)∈c.source:=
    by
      have h₁:∀ᶠ z in 𝓝 s,θ z∈a.target:=θc.continuousAt (a.open_target.mem_nhds si)
      have h₂:∀ᶠ z in 𝓝 s,a.symm (θ z)∈c.source:=by
        have hθ:Tendsto θ (𝓝 s) (𝓝 (θ s)):=θc.continuousAt.tendsto
        have hs:Tendsto a.symm (𝓝 (θ s)) (𝓝 (a.symm (θ s))):=a.symm.continuousAt si
        have hh : a.symm ⁻¹' c.source∈𝓝 (θ s):=hs (c.open_source.mem_nhds sj)
        exact (hθ hh : θ ⁻¹' (a.symm ⁻¹' c.source) ∈ 𝓝 s)
      exact h₁.and h₂
  have chart (z:E)(h:θ z∈a.target ∧ a.symm (θ z)∈c.source):ContDiffAt ℝ ∞ φ z:=by
    let P:=fun (_:ℝ)(y:C)=>y
    have ps:ContMDiff (RModel.prod 𝓘(ℝ,Ω)) 𝓘(ℝ,Ω) ∞ (fun a:ℝ×C=>P a.1 a.2):=contMDiff_snd
    have cs:=the_native_time_dependent_normal_and_angular_transition_on_an_entire_common_arm_is_jointly_smooth_even_at_the_missing_corner κ P ps i j (0,z) h.1 h.2
    exact cs.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have fφ:=chart s ⟨si,sj⟩
  have both:∀ᶠ z in 𝓝 s,z∈O ∧ φ z∈V ∧ θ z∈a.target ∧ a.symm (θ z)∈c.source:=
    by
      have h₁:∀ᶠ z in 𝓝 s,z∈O:=oo.mem_nhds so
      have h₂:∀ᶠ z in 𝓝 s,φ z∈V:=fφ.continuousAt (vo.mem_nhds sv)
      exact h₁.and (h₂.and ang)
  obtain ⟨R,rsub,ro,sr⟩:=_root_.mem_nhds_iff.mp both
  have maps:MapsTo φ R V:=fun z hz=>(rsub hz).2.1
  have sm:ContDiffOn ℝ ∞ φ R:=fun z hz=>(chart z (rsub hz).2.2).contDiffWithinAt
  have read (z:E)(hz:z∈R):Y (φ z)=X z:=by
    obtain ⟨fa,fb,an⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position κ 0 (fun (_:ℝ)(y:C)=>y) i j z
    change J (κ*φ z 0*φ z 1/2) (Real.log (φ z 0)/κ,c.symm (φ z 2,φ z 3))=_
    rw [fa,fb,an]
    have ha:=c.left_inv (rsub hz).2.2.2
    simp only [mul_zero,Real.exp_zero,one_mul,div_one]
    change J _ (_,c.symm (c (a.symm (θ z))))=J _ (_,a.symm (θ z))
    rw [ha]
  have ps(z:E):φ z 0=z 0 ∧ φ z 1=z 1:=by
    obtain ⟨fa,fb,_⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position κ 0 (fun (_:ℝ)(y:C)=>y) i j z
    exact ⟨by simpa [φ] using fa,by simpa [φ] using fb⟩
  have ni:N s=0:=by change s 0 • eAxis 0+s 1 • eAxis 1=0;rw [sa,sb,zero_smul,zero_smul,zero_add]
  have bi:b s=s:=by change s-N s=s;rw [ni,sub_zero]
  have ui:u s=(s,0):=Prod.ext bi ni
  have uc:Continuous u:=b.continuous.prodMk N.continuous
  have gsO(z:E)(hz:z∈O):(G z).det≠0:=(det z hz).ne
  have spray:=horizon_written_spray_contDiffOn G oo (fun i j=>(gs i j).1) gsO
  have regular:RegularSpray G O:=fun _ hz=>(spray.contDiffAt ((oo.preimage continuous_fst).mem_nhds hz)).of_le (by simp)
  have localRay:=the_actual_unit_flights_of_a_fixed_metric_spray_remain_in_each_prescribed_open_room_near_any_of_its_actual_rest_states G O p s A regular (ui ▸ da) R (ro.mem_nhds sr)
  have ua:Tendsto u (𝓝 s) (𝓝 (s,0)):=by simpa only [ui] using (uc.continuousAt : ContinuousAt u s).tendsto
  have vb:∀ᶠ z in 𝓝 s,u (φ z)∈B.domain:=((uc.continuousAt).comp fφ.continuousAt) (B.domain_open.mem_nhds db)
  filter_upwards [ua.eventually localRay,vb,side] with z loc bw posRay
  intro z0 z1
  have adv:∀v∈R,0<v 0→0<v 1→Y (φ v)=H.flow.eval 0 (X v):=fun v hv _ _=>(read v hv).trans (H.flow.zero _).symm
  have oldRaw(v:E)(hv:v∈R)(h0:0<v 0)(h1:0<v 1):PhysicalRegularAt Y (φ v) ∧ G' (φ v)=restMassActualNativeSpacetimeTensorPull Y H.g (φ v) ∧ F' (φ v)=restMassActualNativeSpacetimeTensorPull Y H.F (φ v):=
    fh _ (maps hv) ((ps v).1.symm ▸ h0) ((ps v).2.symm ▸ h1)
  have eq:=simultaneous_normal_flights_on_a_common_local_original_overlap_of_two_fixed_completed_rooms_of_the_same_physical_arm H κ 0 0 (fun (_:ℝ)(y:C)=>y) i j Y X G F G' F' R V ro vo
    (fun a b=>⟨(gs a b).1.mono (fun _ hv=>(rsub hv).1),(gs a b).2.mono (fun _ hv=>(rsub hv).1)⟩) gs'
    (fun v hv=>det v (rsub hv).1) det' sym sym' maps sm
    (fun v hv a b=>⟨(oldRaw v hv a b).1,(gh v (rsub hv).1 a b).1⟩) adv
    (fun v hv a b=>⟨(oldRaw v hv a b).2.1,(oldRaw v hv a b).2.2,(gh v (rsub hv).1 a b).2⟩)
    p q A B z loc.2.1 loc.1 bw (fun t ht=>⟨loc.2.2 t ⟨ht.1.le,ht.2⟩,posRay z0 z1 t ht⟩)
  have ended:A.exp (u z)∈R:=by simpa only [A.unitArc_one loc.1] using loc.2.2 1 (right_mem_Icc.mpr zero_le_one)
  exact ⟨eq,(read _ ended).symm.trans (congrArg Y eq)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.any_two_chosen_actual_arm_writers_on_overlapping_native_angular_rooms_have_one_and_the_same_physical_normal_flight_on_the_entire_open_quadrant_near_each_common_rest
