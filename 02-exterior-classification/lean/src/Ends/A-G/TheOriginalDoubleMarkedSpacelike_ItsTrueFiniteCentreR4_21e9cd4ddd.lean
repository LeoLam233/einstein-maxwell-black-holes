import C30RSeatEndsOneTrueCornerGraphWithPositiveTransverseSlopeHasAUniformClosedRadialProductRoomThroughBothOriginalHorizonFaces
import C30RSeatEndsEveryPositiveDoubleRayEntersTheSamePhysicalExterior
import C30RSeatEndsTheTrueFiniteLogarithmicCylinderSimultaneouslySuppliesItsOriginalFlightsJointContinuityAndPhysicalTimelikeVelocitiesR5
import TOD6_OTHER_END_ACTUAL_AT_ONE_SELECTED_ORIGINAL_SEPARATED_LABEL_ANY_TWO_REAL_OPEN_SIDE_REPRESENTATIVES_HAVE_IDENTICAL_CLOSURES_ON_A_SINGLE_UNRESTRICTED_SPACETIME_NEIGHBORHOOD_R2
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The radius-zero EVENT is supplied here by the original spacelike
section, not by setting its (possibly unbounded) log-height to zero.
The positive points all lie on the given physical side and on the same
actual S₁. Their endpoint at the central double label is its original
physical event; the entire closed patch has one continuous reading. -/
theorem the_true_double_label_of_the_original_degree_one_section_produces_one_continuous_actual_cut_event_on_the_closed_quadrant_including_the_axis_where_its_physical_boundary_changes_face
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(A:H.ActualDoubleAxisMark l.val):
    let p:=l.val.point;let e:=extChartAt STModel p
    let Y:=OriginalCornerTransversePlane A.room.axis;let Q:=A.room.actualAngularLipImmersion
    let k:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
    let J:=fun z:(ℝ×Y)×ℝ=>H.actualExpBase (Q z.1.2,chartBackward p (Q z.1.2) (z.1.1 • k true z.1.2+z.2 • k false z.1.2))
    ∃a>0,∃δ>0,∃V:Set Y,IsOpen V ∧ 0∈V ∧
      ∃(b:ℝ×Y→ℝ)(u v:↥(Ico (0:ℝ) δ)×↥V→ℝ),
        Continuous u ∧ Continuous v ∧ Continuous (fun z=>J ((u z,z.2.val),v z)) ∧
        (∀z,let s:=z.1.val;let y:=z.2.val
          u z∈Ico 0 a ∧ 0≤v z ∧ v z=b (u z,y) ∧ u z*v z=s ∧
          (0<s→0<u z ∧ 0<v z ∧ ∃hx:J ((u z,y),v z)∈A.side,(⟨J ((u z,y),v z),A.inside hx⟩:H.outside)∈R.sectionSet) ∧
          (s=0→u z=0 ∨ v z=0) ∧
          ∀q∈Icc (0:ℝ) a,0≤b (q,y)→q*b (q,y)=s→q=u z) ∧
        ∀z,z.1.val=0→z.2.val=0→u z=0 ∧ v z=0 ∧ J ((u z,z.2.val),v z)=p:=by
  classical
  intro p e Y Q k J
  obtain ⟨_,V₀,side,b,_,eqb,bz,bsm,read,rate⟩:=
    the_actual_degree_one_section_at_its_registered_double_label_has_a_single_real_exponential_height_with_strictly_increasing_product_radius_on_the_selected_wedge R l A
  let L:=cutAxisOrder Y
  let rawMap:=fun a:ℝ×ℝ×Y=>H.actualExpBase (Q a.2.2,chartBackward p (Q a.2.2) (a.1 • k true a.2.2+a.2.1 • k false a.2.2))
  have map(z:(ℝ×Y)×ℝ):rawMap (L z)=J z:=rfl
  have raw:Tendsto rawMap (𝓝 0) (𝓝 p) ∧
      ∀ᶠ a in 𝓝 (0:ℝ×ℝ×Y),0<a.1→0<a.2.1→ rawMap a∈A.side:=
    every_nearby_positive_pair_of_real_outward_affine_readings_enters_the_actual_selected_physical_wedge_in_the_original_two_normal_exponential A
  have tL:Tendsto L (𝓝 0) (𝓝 0):=L.map_zero ▸ L.continuous.tendsto 0
  have n:Tendsto J (𝓝 0) (𝓝 p):=(raw.1.comp tL).congr (fun z=>map z)
  have eqSide:=two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point l.val A.side V₀ A.germ eqb
  have same:∀ᶠ z in 𝓝 (0:(ℝ×Y)×ℝ),J z∈A.side ↔ J z∈V₀:=n.eventually eqSide.1
  have quadrant:∀ᶠ z in 𝓝 (0:(ℝ×Y)×ℝ),0<z.1.1→0<z.2→J z∈A.side:=by
    filter_upwards [tL.eventually raw.2] with z hz
    intro up dn
    rw [←map z]
    exact hz up dn
  let P:=fun z:(ℝ×Y)×ℝ=>∃h:J z∈A.side,(⟨J z,A.inside h⟩:H.outside)∈R.sectionSet
  have property:∀ᶠ z in 𝓝 (0:(ℝ×Y)×ℝ),(P z→z.2=b z.1) ∧ (0<z.1.1→0<z.2→z.2=b z.1→P z):=by
    filter_upwards [same,quadrant,read] with z sides quadrant graph
    constructor
    · rintro ⟨h,sec⟩
      exact (graph (sides.mp h)).mp sec
    · intro hu hv eq
      let h:=quadrant hu hv
      exact ⟨h,(graph (sides.mp h)).mpr eq⟩
  have regular:∀ᶠ v in 𝓝 (0:ℝ×Y),ContDiffAt ℝ 1 b v ∧ 0<fderiv ℝ b v (1,0):=
    ((bsm.of_le (by simp : (1:WithTop ENat)≤∞)).eventually (by simp)).and (rate.mono (fun _ h=>h.2.1))
  obtain ⟨_,rawSmooth,_,rawWin,_⟩:=A.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges.self_of_nhds (fun _=>1) (fun _=>1) contDiffAt_const contDiffAt_const zero_lt_one zero_lt_one
  have fs:ContDiffAt ℝ ∞ (e∘rawMap) (0:ℝ×ℝ×Y):=by
    have prod0 : (0 : ℝ×ℝ×Y) = ((0:ℝ),(0:ℝ),(0:Y)) := rfl
    rw [prod0]
    simpa only [rawMap,k,Q,e,p,Y,one_smul] using rawSmooth
  have sr:∀ᶠ z in 𝓝 (0:ℝ×ℝ×Y),rawMap z∈e.source:=by
    filter_upwards [rawWin] with z hz
    simpa only [rawMap,k,Q,e,p,one_smul] using hz.2
  have smooth:∀ᶠ z in 𝓝 (0:ℝ×ℝ×Y),ContinuousAt rawMap z:=by
    filter_upwards [eventually_eventually_nhds.mpr sr,(fs.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp)] with z hz write
    exact a_written_reading_continuous_in_one_true_chart_with_its_own_physical_source_germ_is_jointly_continuous_in_spacetime p rawMap z hz write.continuousAt
  have cJ:∀ᶠ z in 𝓝 (0:(ℝ×Y)×ℝ),ContinuousAt J z:=by
    filter_upwards [tL.eventually smooth] with z reg
    exact (reg.comp L.continuous.continuousAt).congr_of_eventuallyEq (Eventually.of_forall (fun v=>(map v).symm))
  let W:Set ((ℝ×Y)×ℝ):={z|ContinuousAt J z ∧ ((P z→z.2=b z.1) ∧ (0<z.1.1→0<z.2→z.2=b z.1→P z))}
  have w:W∈𝓝 0:=cJ.and property
  have reg:∀ᶠ z in 𝓝 (0:ℝ×Y),DifferentiableAt ℝ b z ∧ 0<fderiv ℝ b z (1,0):=regular.mono (fun _ h=>⟨h.1.differentiableAt (by simp),h.2⟩)
  obtain ⟨a,ap,δ,dp,V,vo,ov,u,v,cu,cv,paid⟩:=an_actual_oppositely_crossed_smooth_corner_section_pays_a_uniform_closed_product_interval_and_its_true_complementary_normal_readings_in_one_physical_room b 0 bz reg W w
  let X:=↥(Ico (0:ℝ) δ)×↥V
  let Φ:=fun z:X=>((u z,z.2.val),v z)
  have cΦ:Continuous Φ:=(cu.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk cv
  have cj0:J (0:(ℝ×Y)×ℝ)=p:=tendsto_nhds_unique cJ.self_of_nhds.tendsto n
  refine ⟨a,ap,δ,dp,V,vo,ov,b,u,v,cu,cv,?_,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    have wz:Φ z∈W:=(paid z).2.2.2.2.1
    exact wz.1.comp cΦ.continuousAt
  · intro z
    obtain ⟨uA,vp,vb,prod,here,pos,ax,only⟩:=paid z
    refine ⟨uA,vp,vb,prod,?_,?_,only⟩
    · intro sp
      obtain ⟨up,vp'⟩:=pos sp
      exact ⟨up,vp',here.2.2 up vp' vb⟩
    · intro z0
      rcases ax z0 with q|q
      · exact Or.inl q.1
      · exact Or.inr q.1
  · intro z rz yz
    obtain ⟨_,_,vb,_,_,_,_,only⟩:=paid z
    have bz':b (0,z.2.val)=0:=by rw [yz];exact bz
    have uz:(0:ℝ)=u z:=only 0 (left_mem_Icc.mpr ap.le) bz'.ge ((zero_mul _).trans rz.symm)
    have vz:v z=0:=by rw [vb,←uz,bz']
    refine ⟨uz.symm,vz,?_⟩
    rw [←uz,vz,yz]
    exact (congrArg J (show (((0:ℝ),(0:Y)),(0:ℝ)) = (0:(ℝ×Y)×ℝ) from rfl)).trans cj0
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_double_label_of_the_original_degree_one_section_produces_one_continuous_actual_cut_event_on_the_closed_quadrant_including_the_axis_where_its_physical_boundary_changes_face
