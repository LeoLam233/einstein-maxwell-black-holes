import C30RSeatEndsTheGenuinePositiveSpacetimeReadingsOfAnyTwoActualFixedGaussianArmWritersAgreeAsGermsOnEveryCommonOriginalAngularRestEvenWithoutAPhysicalFootR4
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

theorem the_actual_stationary_action_in_the_original_open_positive_arm_carries_its_simultaneous_normal_geodesic_to_the_exact_boosted_flight_above_the_moved_genuine_angular_label
    {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S](H:ClassificationInput (M:=M) (S:=S))
    (κ τ τphys:ℝ)(hk:0<κ)(P:ℝ→C→C)(psmooth:ContMDiff (RModel.prod 𝓘(ℝ,Ω)) 𝓘(ℝ,Ω) ∞ (fun z:ℝ×C=>P z.1 z.2))(J:ℝ→ℝ×C→M)(i j:C)(G F G' F':Cov2)(O V:Set E)(oo:IsOpen O)(vo:IsOpen V)
    (gs:∀a b,ContDiffOn ℝ ∞ (fun z=>G z a b) O ∧ ContDiffOn ℝ ∞ (fun z=>F z a b) O)
    (gs':∀a b,ContDiffOn ℝ ∞ (fun z=>G' z a b) V ∧ ContDiffOn ℝ ∞ (fun z=>F' z a b) V)
    (det:∀z∈O,(G z).det<0)(det':∀z∈V,(G' z).det<0)
    (sym:∀z a b,G z a b=G z b a)(sym':∀z a b,G' z a b=G' z b a)
    (p q:E)(A:ActualChartIVP G O p)(B:ActualChartIVP G' V q):
    let X:=actualArmSpacetimeRead J κ i;let Y:=actualArmSpacetimeRead J κ j
    let φ:=originalGaussianMovingArmChange κ τ P i j
    let N:=actualCornerTwoNormalPart;let b:=actualCornerFootPart
    let u:=fun z:E=>(b z,N z)
    (∀z∈O,0<z 0→0<z 1→PhysicalRegularAt X z ∧ G z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull X H.F z)→
    (∀z∈V,0<z 0→0<z 1→PhysicalRegularAt Y z ∧ G' z=restMassActualNativeSpacetimeTensorPull Y H.g z ∧ F' z=restMassActualNativeSpacetimeTensorPull Y H.F z)→
    (∀z∈O,0<z 0→0<z 1→J (κ*z 0*z 1/2) (Real.log (z 0)/κ+τ,P τ ((chartAt Ω i).symm (z 2,z 3)))=H.flow.eval τphys (X z))→
    ∀s:E,s 0=0→s 1=0→s∈O→φ s∈V→(s 2,s 3)∈(chartAt Ω i).target→P τ ((chartAt Ω i).symm (s 2,s 3))∈(chartAt Ω j).source→
      u s∈A.domain→u (φ s)∈B.domain→
      (∀ᶠ z in 𝓝 s,0<z 0→0<z 1→∀t∈Ioc (0:ℝ) 1,0<(A.unitArc (u z) t).1 0 ∧ 0<(A.unitArc (u z) t).1 1)→
      ∀ᶠ z in 𝓝 s,0<z 0→0<z 1→
        φ (A.exp (u z))=B.exp (u (φ z)) ∧ H.flow.eval τphys (X (A.exp (u z)))=Y (B.exp (u (φ z))):=by
  intro X Y φ N b u gh fh coherent s sa sb so sv si sj da db side
  let θ:=fun z:E=>(z 2,z 3)
  have θc:Continuous θ:=(axisRead 2).continuous.prodMk (axisRead 3).continuous
  let a:=chartAt Ω i;let c:=chartAt Ω j
  have ang:∀ᶠ z in 𝓝 s,θ z∈a.target ∧ P τ (a.symm (θ z))∈c.source:=
    by
      have h₁:∀ᶠ z in 𝓝 s,θ z∈a.target:=θc.continuousAt (a.open_target.mem_nhds si)
      have pc:Continuous (P τ):=by
        have smooth:ContMDiff 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ (P τ):=psmooth.comp (contMDiff_const.prodMk contMDiff_id)
        exact smooth.continuous
      have h₂:∀ᶠ z in 𝓝 s,P τ (a.symm (θ z))∈c.source:=by
        have hθ:Tendsto θ (𝓝 s) (𝓝 (θ s)):=θc.continuousAt.tendsto
        have hs:Tendsto a.symm (𝓝 (θ s)) (𝓝 (a.symm (θ s))):=a.symm.continuousAt si
        have pc':Tendsto (P τ) (𝓝 (a.symm (θ s))) (𝓝 (P τ (a.symm (θ s)))):=pc.tendsto _
        have hh : a.symm ⁻¹' ((P τ) ⁻¹' c.source)∈𝓝 (θ s):=hs (pc' (c.open_source.mem_nhds sj))
        exact (hθ hh : θ ⁻¹' (a.symm ⁻¹' ((P τ) ⁻¹' c.source)) ∈ 𝓝 s)
      exact h₁.and h₂
  have chart (z:E)(h:θ z∈a.target ∧ P τ (a.symm (θ z))∈c.source):ContDiffAt ℝ ∞ φ z:=by
    have cs:=the_native_time_dependent_normal_and_angular_transition_on_an_entire_common_arm_is_jointly_smooth_even_at_the_missing_corner κ P psmooth i j (τ,z) h.1 h.2
    exact cs.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have fφ:=chart s ⟨si,sj⟩
  have both:∀ᶠ z in 𝓝 s,z∈O ∧ φ z∈V ∧ θ z∈a.target ∧ P τ (a.symm (θ z))∈c.source:=
    by
      have h₁:∀ᶠ z in 𝓝 s,z∈O:=oo.mem_nhds so
      have h₂:∀ᶠ z in 𝓝 s,φ z∈V:=fφ.continuousAt (vo.mem_nhds sv)
      exact h₁.and (h₂.and ang)
  obtain ⟨R,rsub,ro,sr⟩:=_root_.mem_nhds_iff.mp both
  have maps:MapsTo φ R V:=fun z hz=>(rsub hz).2.1
  have sm:ContDiffOn ℝ ∞ φ R:=fun z hz=>(chart z (rsub hz).2.2).contDiffWithinAt
  have read (z:E)(hz:z∈R)(ha:0<z 0)(hb:0<z 1):Y (φ z)=H.flow.eval τphys (X z):=by
    obtain ⟨fa,fb,an⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position κ τ P i j z
    change J (κ*φ z 0*φ z 1/2) (Real.log (φ z 0)/κ,c.symm (φ z 2,φ z 3))=_
    rw [fa,fb,an]
    have hangle:P τ (a.symm (θ z))∈c.source:=(rsub hz).2.2.2
    change J (κ*(Real.exp (κ*τ)*z 0)*(z 1/Real.exp (κ*τ))/2) (Real.log (Real.exp (κ*τ)*z 0)/κ,c.symm (c (P τ (a.symm (θ z)))))=_
    rw [c.left_inv hangle]
    have rad:κ*(Real.exp (κ*τ)*z 0)*(z 1/Real.exp (κ*τ))/2=κ*z 0*z 1/2:=by
      field_simp [Real.exp_ne_zero] <;> ring
    have clock:Real.log (Real.exp (κ*τ)*z 0)/κ=Real.log (z 0)/κ+τ:=by
      rw [Real.log_mul (Real.exp_ne_zero _) ha.ne',Real.log_exp]
      field_simp [hk.ne'] <;> ring
    rw [rad,clock]
    exact coherent z (rsub hz).1 ha hb
  have ps(z:E)(ha:0<z 0)(hb:0<z 1):0<φ z 0 ∧ 0<φ z 1:=by
    obtain ⟨fa,fb,_⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position κ τ P i j z
    exact ⟨fa.symm ▸ mul_pos (Real.exp_pos _) ha,fb.symm ▸ div_pos hb (Real.exp_pos _)⟩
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
  have oldRaw(v:E)(hv:v∈R)(h0:0<v 0)(h1:0<v 1):PhysicalRegularAt Y (φ v) ∧ G' (φ v)=restMassActualNativeSpacetimeTensorPull Y H.g (φ v) ∧ F' (φ v)=restMassActualNativeSpacetimeTensorPull Y H.F (φ v):=
    fh _ (maps hv) (ps v h0 h1).1 (ps v h0 h1).2
  have eq:=simultaneous_normal_flights_on_a_common_local_original_overlap_of_two_fixed_completed_rooms_of_the_same_physical_arm H κ τ τphys P i j Y X G F G' F' R V ro vo
    (fun a b=>⟨(gs a b).1.mono (fun _ hv=>(rsub hv).1),(gs a b).2.mono (fun _ hv=>(rsub hv).1)⟩) gs'
    (fun v hv=>det v (rsub hv).1) det' sym sym' maps sm
    (fun v hv a b=>⟨(oldRaw v hv a b).1,(gh v (rsub hv).1 a b).1⟩) read
    (fun v hv a b=>⟨(oldRaw v hv a b).2.1,(oldRaw v hv a b).2.2,(gh v (rsub hv).1 a b).2⟩)
    p q A B z loc.2.1 loc.1 bw (fun t ht=>⟨loc.2.2 t ⟨ht.1.le,ht.2⟩,posRay z0 z1 t ht⟩)
  have ended:A.exp (u z)∈R:=by simpa only [A.unitArc_one loc.1] using loc.2.2 1 (right_mem_Icc.mpr zero_le_one)
  have endPos:=posRay z0 z1 1 (right_mem_Ioc.mpr zero_lt_one)
  rw [A.unitArc_one loc.1] at endPos
  exact ⟨eq,(read _ ended endPos.1 endPos.2).symm.trans (congrArg Y eq)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_stationary_action_in_the_original_open_positive_arm_carries_its_simultaneous_normal_geodesic_to_the_exact_boosted_flight_above_the_moved_genuine_angular_label
