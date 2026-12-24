import C30RTod5TheGenuineMeasuredPositiveFiniteEndOfTheSameOldBookPaysItsNativeJacobiTraceDirectlyAtEachActualAngularMarkR5
import C30RTod5TheSameActualFiniteAngularReceivingRoomSuppliesItsOpenPhysicalCenterFootAndSmoothOriginalMeridianTime
import C30RTod5TheSameActualOrdinaryPositiveGaussianMarkSuppliesAnOriginalSmoothSignedKillingWriterAtTheSameCenterAndBothTrueOrientations
import C30RTod5TheLiteralUnmodifiedOrdinaryPositiveFiniteMeridianEventReadsTheSameOldMaximalHeightAtItsOwnHyperbolicRadiusR2

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric C30RSeatEnds ClassificationInput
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
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace A C][IsManifold I₂ ∞ C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

theorem c30rTod5_the_actual_ordinary_positive_end_pays_the_same_native_old_Jacobi_lapse_at_its_own_angular_mark_with_no_extra_regular_graph
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(unit:N.a=1)(Qe:ActualNormalizedErnstPotentials H)
    {u:Q→ℝ}{k:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N u k)(tag:K.hasNativeWindows)
    (e:OpenPartialHomeomorph Q (ℝ×C))(J:ℝ→ℝ×C→M)(P:StationaryFlow C)
    (up:Bool)(κ T l η B:ℝ)(kp:0<κ)(ηp:0<η)(B0:0≤B)
    (ps:ContMDiff PC I₂ ∞ (fun p:ℝ×C=>P.eval p.1 p.2))(P0:∀y,P.eval 0 y=y)
    (PA:∀s t y,P.eval (s+t) y=P.eval s (P.eval t y))
    (i:C)(A₁:ActualNativeGaussianFermiWriter H J κ T i)(W:OriginalCountedSignedSharpOrdinaryRoom Qe adm A₁)
    (U:Opens E):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:=orientedStationaryTime up 1
    let phase:=fun t:ℝ=>P.eval (σ*t)
    let a:=chartAt A i
    let X:=actualArmSpacetimeRead J κ i
    let μ:=Real.sqrt (κ/2)
    let z:=c30rTod5ActualFiniteAngularFoot (a i)
    let Z:=actualAxisRepack.symm (0,z)
    let Q₀:=fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
    let QO:=fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
    let S:=restMassActualOriginalGraphSection H τ N u
    (∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,phase t v.2))→
    (∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))→
    c30rTod5LiftArmScreen (a i)∈U→(U:Set E)⊆W.O→
    C30RTod6ClosedRegularWedge Q₀ QO μ μ⁻¹ (c30rTod5LiftArmScreen (a i)) U→
    c30rTod6NativeFullCoefficientChamber Q₀ (c30rTod5LiftArmScreen (a i)) U→
    (∀s∈Icc (0:ℝ) 1,actualGraphFaceMetricPull (Q₀ s)=Q₀ s)→
    ContMDiff CutModel RModel ∞ u→ContMDiff CutModel STModel ∞ S→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
    (∀q:Q,∀v:TangentSpace CutModel q,let w:=mfderiv CutModel STModel S q v;0≤H.g (S q) w w)→
    ∀h:ℝ×C→ℝ,ContMDiffOn PC RModel ∞ h (Ioi l×ˢuniv)→
    (∀p∈Ioi l×ˢ(univ:Set C),|h p|≤B)→
    (∀s>l,∀y,h (s,phase (u (e.symm (s,y))) y)=u (e.symm (s,y)))→
    (∀s>l,∀y,u (e.symm (s,phase (-h (s,y)) y))=h (s,y))→
    ∀ε>0,∃O:Set C,IsOpen O ∧ i∈O ∧ ∃d>0,∀p∈e.target,
      phase (u (e.symm p)) p.2∈O→Real.exp (-p.1)<d→|K.N (e.symm p)|<ε:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ phase a X μ z Z Q₀ QO S flight Jzero Ui Uw wedge nat rev us Ss old sp h hs hb fw bw
  have ss:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have βk:|κ*σ|≤κ:=by cases up <;> simp [σ,orientedStationaryTime,abs_of_pos kp]
  have μp:0<μ:=Real.sqrt_pos.mpr (half_pos kp)
  have νp:0<μ⁻¹:=inv_pos.mpr μp
  have Pz:∀y,phase 0 y=y:=fun y=>by simp [phase,P0]
  have Pa:∀s t y,phase (s+t) y=phase s (phase t y):=fun s t y=>by
    simp only [phase,mul_add,PA]
  have act:c30rTod5LiftArmScreen (a i)∈A₁.O:=W.domain (Uw Ui)
  obtain ⟨O,Oo,ic,Kraw,ks,kn,raw⟩:=
    c30rTod5_the_same_actual_ordinary_positive_gravity_mark_has_its_original_smooth_Killing_boost_and_true_two_normal_legs_in_a_single_signed_room
      J P up κ T η kp ηp ps P0 i A₁ act flight
  have z₀:Z=c30rTod5LiftArmScreen (a i):=by
    apply c30rTod5CanonicalTravelSlots.injective
    change (0,z 0,(z 1,z 2))=c30rTod5CanonicalTravelSlots (c30rTod5LiftArmScreen (a i))
    ext <;> simp [z,c30rTod5CanonicalTravelSlots,c30rTod5ActualFiniteAngularFoot,c30rTod5LiftArmScreen,eAxis,endUnitAxis]
  have zp:c30rTod6PhysicalNullRelabel μ μ⁻¹ Z=c30rTod5LiftArmScreen (a i):=by
    rw [z₀]
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [c30rTod6PhysicalNullRelabel,c30rTod5LiftArmScreen,eAxis,axisRead,ContinuousLinearMap.smulRight_apply]
  have Qw:C30RTod6ClosedRegularWedge Q₀ QO μ μ⁻¹ Z U:=z₀.symm ▸ wedge
  have Qn:c30rTod6NativeFullCoefficientChamber Q₀ Z U:=z₀.symm ▸ nat
  have bi:EqOn (u∘e.symm∘(fun p:ℝ×C=>(p.1,phase (-h p) p.2))) h (Ioi l×ˢuniv):=
    fun p hp=>bw p.1 hp.1 p.2
  let qpt:H.actualOutsideOpen:=N.product (0,e.symm (l+1,i))
  obtain ⟨d₁,d₁p,m,mp,M₀,Mp,price⟩:=
    c30rTod5_the_same_actual_ordinary_positive_end_and_its_true_old_corotating_roof_pay_each_normalized_center_needed_for_the_same_regular_meridian
      adm N Qe e u h J P κ σ T l η kp ss ηp flight Jzero i A₁ W B B0 qpt us old hs hb bi
  obtain ⟨A₀,A₀o,A₀i,A₀t,cover⟩:=
    c30rTod5_the_actual_finite_center_foot_belongs_to_one_true_open_angular_neighborhood_inside_the_same_compact_material_cover
      a W.near W.open_near i W.center W.chart W.K W.cast_foot d₁ d₁p
  obtain ⟨d₂,d₂p,real⟩:=
    c30rTod5_the_true_ordinary_regular_meridian_and_its_same_corotating_height_have_their_exact_old_section_event_for_every_small_actual_radius
      N e J P κ σ l η kp ss ηp flight Jzero i u h bw
  let d:=min (Real.exp (-l)) (min d₁ d₂)
  have dp:0<d:=lt_min (Real.exp_pos _) (lt_min d₁p d₂p)
  have dl:d≤Real.exp (-l):=min_le_left _ _
  have dL:d≤d₁:=(min_le_right _ _).trans (min_le_left _ _)
  have dR:d≤d₂:=(min_le_right _ _).trans (min_le_right _ _)
  have as₁:ContMDiffOn I₂ I₂ ∞ a.symm a.target:=contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=i)
  exact c30rTod5_one_fixed_physical_positive_gravity_end_reads_the_same_old_Jacobi_lapse_near_its_actual_corotating_angular_mark
    N unit Qe K tag e a i (mem_chart_source A i) phase Pz Pa h l κ (κ*σ) B μ μ⁻¹ d m M₀
    kp βk B0 μp νp dp dl mp Mp A₀ A₀o A₀i A₀t X Kraw O Oo Q₀ U (zp.symm ▸ ic) Qw Qn rev ks kn raw us Ss old sp
    (c30rTod5_the_original_measured_corotating_height_is_smooth_in_the_actual_positive_radius_and_angular_writer a A₀ A₀o A₀t h l d (κ*σ) dl as₁ hs)
    (fun s hs y=>hb (s,y) ⟨hs,mem_univ _⟩) fw
    (by
      intro p hp
      simpa only [mul_assoc,phase,S,restMassActualOriginalGraphSection] using
        real p ⟨⟨hp.1.1,hp.1.2.trans_le dR⟩,A₀t hp.2⟩)
    (by
      intro y hy ε ep
      have v:=price y (cover hy) ε ⟨ep.1,ep.2.le.trans dL⟩
      have roof:(fun x:V=>(κ*σ)*h (-Real.log (ε*x 0),a.symm (y.1+ε*x 1,y.2+ε*x 2))/κ)=
        (fun x:V=>σ*h (-Real.log (c30rTod5FiniteZoomSpaceRadius ε x),a.symm (c30rTod5FiniteZoomSpaceAngle y ε x))) :=by
        funext x
        have pair:((y.1+ε*x 1,y.2+ε*x 2):A)=y + ε • ((x 1,x 2):A):=by ext <;> rfl
        simp only [pair,c30rTod5FiniteZoomSpaceRadius,c30rTod5FiniteZoomSpaceAngle,mul_assoc]
        field_simp [kp.ne'] <;> ring
      simpa only [roof] using v)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_ordinary_positive_end_pays_the_same_native_old_Jacobi_lapse_at_its_own_angular_mark_with_no_extra_regular_graph
