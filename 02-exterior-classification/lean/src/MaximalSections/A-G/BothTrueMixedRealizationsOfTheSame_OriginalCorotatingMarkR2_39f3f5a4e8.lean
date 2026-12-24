import C30RTod5TheGenuineMeasuredPositiveFiniteEndOfTheSameOldBookPaysItsNativeJacobiTraceDirectlyAtEachActualAngularMarkR5
import C30RTod5TheSameActualFiniteAngularReceivingRoomSuppliesItsOpenPhysicalCenterFootAndSmoothOriginalMeridianTime
import C30RTod5TheActualSignedFiniteFlowGeneratorKeepsBothOfItsMeasuredNormalBoostComponentsBeforeAnyRegularRecut
import C30RTod5TheSameSelectedWhollyOrPartlyAttainedFiniteEndPaysAllMeasuredOldCentersFromItsOwnGenuineNormalizedMixedRoomR2
import C30RTod5EachOriginalMixedTrueRegularMeridianAtItsSmallMaterialRadiusWritesExactlyTheSameOldMaximalSectionOnItsPositiveSideR2
import C30RTod5OneGenuineRegularFiniteEndRoomGivesAnActualSmallHyperbolicMeridianAndItsFullRegularTrappedHalfBallR3

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,A)
local notation "PC" => (RModel.prod I₂)
variable {M S C D:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace A C][IsManifold I₂ ∞ C][TopologicalSpace D]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

theorem c30rTod5_the_same_original_wholly_or_partly_attained_positive_end_pays_its_old_Jacobi_trace_at_the_true_mixed_mark_from_its_actual_meridian_without_a_separate_reflected_graph
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(unit:N.a=1)(Qe:ActualNormalizedErnstPotentials H)
    {u:Q→ℝ}{k:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N u k)(tag:K.hasNativeWindows)
    (e:OpenPartialHomeomorph Q (ℝ×C))(mark:C≃ₜD)(J:A×D→M)(P:StationaryFlow C)
    (κ l η B:ℝ)(kp:0<κ)(ηp:0<η)(B0:0≤B)
    (P0:∀y,P.eval 0 y=y)(PA:∀s t y,P.eval (s+t) y=P.eval s (P.eval t y))
    (i:C)(A₁:OriginalCountedPhysicalRindlerPatch H J κ (mark i))(W:OriginalCountedSignedSharpRindlerRoom Qe adm A₁)
    (U:Opens E):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let a:=mark.toOpenPartialHomeomorph.trans A₁.θ
    let motion:=fun p:ℝ×D=>mark (P.eval p.1 (mark.symm p.2))
    let X:=A₁.X
    let z:=c30rTod5ActualFiniteAngularFoot (a i)
    let Z:=actualAxisRepack.symm (0,z)
    let Q₀:=fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
    let QO:=fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
    let S:=restMassActualOriginalGraphSection H τ N u
    ContMDiffOn I₂ I₂ ∞ a.symm a.target→Continuous motion→
    (∀p∈truePositiveNormalSquare η,∀s:ℝ,
      (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
      J ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),motion (s,y))=H.flow.eval s (J (p,y)))→
    (∀s>l,∀y,(N.product (0,e.symm (s,y))).val=J ((Real.exp (-s),Real.exp (-s)),mark y))→
    C30RTod6ClosedRegularWedge Q₀ QO 1 1 (c30rTod5LiftArmScreen (A₁.θ (mark i))) U→
    c30rTod6NativeFullCoefficientChamber Q₀ (c30rTod5LiftArmScreen (A₁.θ (mark i))) U→
    (∀s∈Icc (0:ℝ) 1,actualGraphFaceMetricPull (Q₀ s)=Q₀ s)→
    ContMDiff CutModel RModel ∞ u→ContMDiff CutModel STModel ∞ S→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
    (∀q:Q,∀v:TangentSpace CutModel q,let w:=mfderiv CutModel STModel S q v;0≤H.g (S q) w w)→
    ∀h:ℝ×C→ℝ,ContMDiffOn PC RModel ∞ h (Ioi l×ˢuniv)→
    (∀p∈Ioi l×ˢ(univ:Set C),|h p|≤B)→
    (∀s>l,∀y,h (s,P.eval (u (e.symm (s,y))) y)=u (e.symm (s,y)))→
    (∀s>l,∀y,u (e.symm (s,P.eval (-h (s,y)) y))=h (s,y))→
    ∀ε>0,∃O:Set C,IsOpen O ∧ i∈O ∧ ∃d>0,∀p∈e.target,
      P.eval (u (e.symm p)) p.2∈O→Real.exp (-p.1)<d→|K.N (e.symm p)|<ε:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro a motion X z Z Q₀ QO S aS mc act Jzero wedge nat rev us Ss old sp h hs hb fw bw
  have flight(r:ℝ)(hr:r∈Ioo 0 η)(t:ℝ)(y:C)
      (H₁:(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η):
      H.flow.eval t (J ((r,r),mark y))=J ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)):=by
    have hx:(Real.exp (κ*t)*r,Real.exp (-(κ*t))*r)∈truePositiveNormalSquare η:=by simpa only [mul_comm] using H₁
    have v:=act (r,r) ⟨hr,hr⟩ t hx (mark y)
    simpa only [motion,mark.symm_apply_apply,mul_comm] using v.symm
  have id₀(y:D):motion (0,y)=y:=by simp [motion,P0]
  obtain ⟨O,Oo,ic,Oin,angular,ks,push⟩:=
    the_very_same_actual_positive_double_normal_patch_produces_its_signed_original_Killing_vector_with_its_two_genuine_normal_boosts_and_native_angular_time_derivative
      H J κ η ηp motion mc id₀ act (mark i) A₁
  let Pmark:=fun p:ℝ×A=>A₁.θ (motion (p.1,A₁.θ.symm p.2))
  let Kraw:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ Pmark)
  have kn(x:E)(hx:x∈O):Kraw x 0=κ*x 0 ∧ Kraw x 1= -(κ*x 1):=
    c30rTod5_the_true_written_signed_boost_generator_reads_both_actual_normal_legs_of_its_own_physical_time_motion κ Pmark x (angular x hx)
  have phys(x:E)(hx:x∈O)(xp:0<x 0)(xq:0<x 1):
      ContMDiffAt NativeSpaceTimeModel STModel ∞ X x ∧ X x∈H.outside ∧
      mfderiv NativeSpaceTimeModel STModel X x (Kraw x)=H.T (X x):=by
    have p:=A₁.positive_room x (Oin hx) xp xq
    exact ⟨p.1.1,p.2.1,push x hx xp xq⟩
  have yr:a i=A₁.θ (mark i):=rfl
  have z₀:Z=c30rTod5LiftArmScreen (A₁.θ (mark i)):=by
    rw [←yr]
    apply c30rTod5CanonicalTravelSlots.injective
    change (0,z 0,(z 1,z 2))=c30rTod5CanonicalTravelSlots (c30rTod5LiftArmScreen (a i))
    ext <;> simp [z,c30rTod5CanonicalTravelSlots,c30rTod5ActualFiniteAngularFoot,c30rTod5LiftArmScreen,eAxis,endUnitAxis]
  let F:=c30rTod6PhysicalNullRelabel 1 1
  have FZ:F Z=c30rTod5LiftArmScreen (A₁.θ (mark i)):=by
    rw [z₀]
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [F,c30rTod6PhysicalNullRelabel,c30rTod5LiftArmScreen,eAxis,axisRead,ContinuousLinearMap.smulRight_apply]
  have Qw:C30RTod6ClosedRegularWedge Q₀ QO 1 1 Z U:=z₀.symm ▸ wedge
  have Qn:c30rTod6NativeFullCoefficientChamber Q₀ Z U:=z₀.symm ▸ nat
  let near:=mark ⁻¹' W.near
  have nearI:i∈near:=W.center
  have nas:near⊆a.source:=fun y hy=>⟨mem_univ _,W.chart hy⟩
  have abi:EqOn (u∘e.symm∘(fun p:ℝ×C=>(p.1,P.eval (-h p) p.2))) h (Ioi l×ˢuniv):=
    fun p hp=>bw p.1 hp.1 p.2
  let qpt:H.actualOutsideOpen:=N.product (0,e.symm (l+1,i))
  obtain ⟨d₁,d₁p,m,mp,M₀,Mp,price⟩:=
    c30rTod5_both_selected_mixed_finite_geometries_pay_the_actual_old_corotating_sections_complete_center_for_the_regular_meridian_in_their_own_normal_units
      adm N Qe e u h mark J P κ l η kp ηp flight Jzero (mark i) A₁ W B B0 qpt us old aS hs hb abi
  obtain ⟨A₀,A₀o,A₀i,A₀t,cover⟩:=
    c30rTod5_the_actual_finite_center_foot_belongs_to_one_true_open_angular_neighborhood_inside_the_same_compact_material_cover
      a near (W.open_near.preimage mark.continuous) i nearI nas W.K (fun y hy=>W.cast_foot (mark y) hy) d₁ d₁p
  have hBound(s:ℝ)(hp:l<s)(y:C):|h (s,y)|≤B:=hb (s,y) ⟨hp,mem_univ _⟩
  obtain ⟨d₂,d₂p,real⟩:=
    c30rTod5_both_actual_mixed_old_regular_meridians_read_the_same_true_old_graph_with_its_original_mark_and_unmodified_radius
      N e mark J P κ l η B kp ηp flight Jzero (mark i) A₁ u h bw hBound
  let dmax:=min (Real.exp (-l)) (min d₁ d₂)
  have dpos:0<dmax:=lt_min (Real.exp_pos _) (lt_min d₁p d₂p)
  have dz:F (c30rTod5CanonicalTravelSlots.symm (0,0,a i))∈A₁.O:=by
    have exactZ:c30rTod5CanonicalTravelSlots.symm (0,0,a i)=Z:=by
      apply c30rTod5CanonicalTravelSlots.injective
      rw [c30rTod5CanonicalTravelSlots.apply_symm_apply]
      change ((0,0,a i):ℝ×ℝ×A)=(0,z 0,(z 1,z 2))
      ext <;> simp [z,c30rTod5ActualFiniteAngularFoot,endUnitAxis]
    rw [exactZ,FZ]
    exact Oin ic
  obtain ⟨A',A'o,A'i,A's,d,dp,dd,small⟩:=
    c30rTod5_one_actual_regular_spacetime_open_at_its_finite_angular_axis_contains_all_small_original_hyperbolic_meridians_at_bounded_boost
      (F ⁻¹' (A₁.O:Set E)) (A₁.O.isOpen.preimage F.continuous) A₀ A₀o (a i) A₀i dz dmax (κ*B) dpos
  have dl:d≤Real.exp (-l):=dd.le.trans (min_le_left _ _)
  have dL:d≤d₁:=dd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have dR:d≤d₂:=dd.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact c30rTod5_one_fixed_physical_positive_gravity_end_reads_the_same_old_Jacobi_lapse_near_its_actual_corotating_angular_mark
    N unit Qe K tag e a i (nas nearI) P.eval P0 PA h l κ κ B 1 1 d m M₀
    kp (by rw [abs_of_pos kp]) B0 zero_lt_one zero_lt_one dp dl mp Mp A' A'o A'i (A's.trans A₀t)
    X Kraw O Oo Q₀ U (FZ.symm ▸ ic) Qw Qn rev ks kn phys us Ss old sp
    (c30rTod5_the_original_measured_corotating_height_is_smooth_in_the_actual_positive_radius_and_angular_writer a A' A'o (A's.trans A₀t) h l d κ dl aS hs)
    hBound fw
    (by
      intro p hp
      have late:l< -Real.log p.1:=by
        have f:=Real.log_lt_log hp.1.1 (hp.1.2.trans_le dl)
        rw [Real.log_exp] at f
        linarith
      have ht:|κ*h (-Real.log p.1,a.symm p.2)|≤κ*B:=by
        rw [abs_mul,abs_of_pos kp]
        exact mul_le_mul_of_nonneg_left (hBound _ late _) kp.le
      exact real p ⟨⟨hp.1.1,hp.1.2.trans_le dR⟩,A₀t (A's hp.2)⟩
        (small p.1 hp.1 p.2 hp.2 _ ht))
    (by
      intro y hy ε ep
      have v:=price y (by rw [←yr];exact cover (A's hy)) ε ⟨ep.1,ep.2.le.trans dL⟩
      have roof:(fun x:V=>κ*h (-Real.log (ε*x 0),a.symm (y.1+ε*x 1,y.2+ε*x 2))/κ)=
        (fun x:V=>h (-Real.log (c30rTod5FiniteZoomSpaceRadius ε x),a.symm (c30rTod5FiniteZoomSpaceAngle y ε x))) :=by
        funext x
        have pair:((y.1+ε*x 1,y.2+ε*x 2):A)=y + ε • ((x 1,x 2):A):=by ext <;> rfl
        simp only [pair,c30rTod5FiniteZoomSpaceRadius,c30rTod5FiniteZoomSpaceAngle]
        field_simp [kp.ne']
      simpa only [roof] using v)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_wholly_or_partly_attained_positive_end_pays_its_old_Jacobi_trace_at_the_true_mixed_mark_from_its_actual_meridian_without_a_separate_reflected_graph
