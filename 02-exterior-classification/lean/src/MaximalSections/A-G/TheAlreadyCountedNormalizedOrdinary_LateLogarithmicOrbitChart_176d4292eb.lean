import C30RSeatEndsTod6.C30RSeatEndsTheTrueStationaryProductLiftsTheInverseOfItsActualZeroTimeEndReferenceSmoothlyOnTheWholeNativeRadiusAndAngleRoomR4
import C30RSeatEndsTheCountedLogarithmicProductOfAnActualZeroTimeReferenceInTheOriginalOrbitSpaceIsSmoothInBothDirectionsInItsMaterialChartAndReadsItsExactPhysicalRadiusAndAngularLabelR4
import C30RSeatEndsTheActualAFRoofAndEachCountedOrdinaryLogarithmicEndOfTheAlreadyNormalizedPhysicalRosterExcludeAllNegativeSurfaceGravitiesWithoutASeparatelySuppliedFarOrbit

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)

private theorem fixed_normalized_native_radius_branch
    {H:ClassificationInput (M:=M) (S:=S)}{R:OriginalC30RSignedDegreeSection H}
    {c:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R c)
    (x:↥(Ioo (0:ℝ) D.a)×↥c.val):
    ∃B:OpenPartialHomeomorph (ℝ×↥c.val) (OrbitSpace H.flow H.outside),
      (x.1.val,x.2)∈B.source ∧ B (x.1.val,x.2)=D.b x ∧
      ∀w∈B.source,∃r:↥(Ioo (0:ℝ) D.a),r.val=w.1 ∧ B w=D.b (r,w.2):=by
  classical
  let X:=↥(Ioo (0:ℝ) D.a)×↥c.val
  let incl:X→ℝ×↥c.val:=fun z=>(z.1.val,z.2)
  letI :Nonempty X:=⟨x⟩
  have op:Topology.IsOpenEmbedding incl:=isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id
  let L:=op.toOpenPartialHomeomorph incl
  have ls(z:X):z∈L.source:=by rw [op.toOpenPartialHomeomorph_source];exact mem_univ z
  have fv(z:X):L z=incl z:=congrFun (op.toOpenPartialHomeomorph_apply _) z
  have it:incl x∈L.target:=by rw [←fv];exact L.map_source (ls x)
  have back:L.symm (incl x)=x:=by rw [←fv];exact L.left_inv (ls x)
  obtain ⟨G,gx,_,eq⟩:=D.native x
  let B:=L.symm.trans G
  have bs:incl x∈B.source:=by
    refine ⟨it,?_⟩
    change L.symm (incl x) ∈ G.source
    rw [back]; exact gx
  have bx:B (incl x)=D.b x:=by change G (L.symm (incl x))=D.b x;rw [back];exact eq _
  refine ⟨B,bs,bx,?_⟩
  intro w hw
  have wr:incl (L.symm w)=w:=(fv _).symm.trans (L.right_inv hw.1)
  let a:=L.symm w
  have rad:a.1.val=w.1:=congrArg Prod.fst wr
  have ang:a.2=w.2:=congrArg Prod.snd wr
  refine ⟨a.1,rad,?_⟩
  change G a=D.b (a.1,w.2)
  exact (eq a).trans (congrArg D.b (Prod.ext rfl ang))


/-- This is the fixed normalized reference, not an existential second
ordinary material construction. The signed spacetime local inverse at
positive radius pays both original quotient derivatives on all late
points of the given log chart. -/
theorem c30rTod5_the_same_log_orbit_chart_is_smooth_deep_inside_every_already_normalized_counted_ordinary_writer
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {c:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R c)
    [ChartedSpace (ℝ×ℝ) ↥c.val][IsManifold I₂ ∞ ↥c.val]
    (J:ℝ×(ℝ×↥c.val)→M)
    (ps:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2))
    (base:∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,
      ∃h:J (v.1.val,0,v.2)∈H.outside,D.b v=H.actualOrbitProjection ⟨J (v.1.val,0,v.2),h⟩)
    (up:Bool)(ε:ℝ)(ep:0<ε)
    (transport:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×↥c.val,∀s,
      J (r,w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J (r,w)))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))(t:ℝ)(tp:0<t)(ta:t<D.a)
    (et:e.target=Ioi (-Real.log t)×ˢ(univ:Set ↥c.val))
    (eread:∀a,-Real.log t<a→∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-a) ∧ e.symm (a,y)=D.b (r,y))
    (δ:ℝ)(δp:0<δ)
    (rooms:∀r∈Ioo (0:ℝ) δ,∀y:↥c.val,
      ∃U:OpenPartialHomeomorph (ℝ×(ℝ×↥c.val)) M,
        (r,0,y)∈U.source ∧ EqOn J U U.source ∧
        (∀z∈U.source,ContMDiffAt (RModel.prod (RModel.prod I₂)) STModel ∞ J z ∧
          ContMDiffAt STModel (RModel.prod (RModel.prod I₂)) ∞ U.symm (J z))) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ∀a,max (max (-Real.log t) (-Real.log ε)) (-Real.log δ)<a→∀y:↥c.val,
      ContMDiffAt (RModel.prod I₂) CutModel ∞ e.symm (a,y) ∧
      ContMDiffAt CutModel (RModel.prod I₂) ∞ e (e.symm (a,y)) := by
  classical
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro a ha y
  let r:=Real.exp (-a)
  have h1:-Real.log t<a:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt ha
  have h2:-Real.log ε<a:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt ha
  have h3:-Real.log δ<a:=(le_max_right _ _).trans_lt ha
  have radLess {b:ℝ}(h:0<b)(l:-Real.log b<a):r<b:=by
    change Real.exp (-a)<b
    have x:-a<Real.log b:=by linarith only [l]
    exact (Real.exp_lt_exp.mpr x).trans_eq (Real.exp_log h)
  have rp:0<r:=Real.exp_pos _
  have ra:r<D.a:=(radLess tp h1).trans ta
  let x:↥(Ioo (0:ℝ) D.a)×↥c.val:=(⟨r,rp,ra⟩,y)
  obtain ⟨B,bs,_,values⟩:=fixed_normalized_native_radius_branch D x
  obtain ⟨U,uz,exactJ,full⟩:=rooms r ⟨rp,radLess δp h3⟩ y
  have scalar(s:ℝ):orientedStationaryTime up s=orientedStationaryTime up 1*s:=by
    cases up <;> simp [orientedStationaryTime]
  have ref:∀ᶠ w:ℝ×↥c.val in 𝓝 (r,y),∃h:J (w.1,0,w.2)∈H.outside,
      B w=H.actualOrbitProjection ⟨J (w.1,0,w.2),h⟩:=by
    filter_upwards [B.open_source.mem_nhds bs] with w hw
    obtain ⟨r',hr',val⟩:=values w hw
    have wr:(r'.val,((0:ℝ),w.2))=(w.1,((0:ℝ),w.2)):=Prod.ext hr' rfl
    obtain ⟨ex,bref⟩:=base (r',w.2)
    have h:J (w.1,0,w.2)∈H.outside:=(congrArg J wr) ▸ ex
    exact ⟨h,val.trans (bref.trans (congrArg H.actualOrbitProjection (Subtype.ext (congrArg J wr))))⟩
  have law:∀ᶠ z:ℝ×(ℝ×↥c.val) in 𝓝 (r,(0,y)),
      H.flow.eval (orientedStationaryTime up 1*z.2.1) (J (z.1,0,D.P.eval (-z.2.1) z.2.2))=J z:=by
    have openr:IsOpen {z:ℝ×(ℝ×↥c.val)|z.1∈Ioo (0:ℝ) ε}:=isOpen_Ioo.preimage continuous_fst
    filter_upwards [openr.mem_nhds (show (r,(0,y))∈{z:ℝ×(ℝ×↥c.val)|z.1∈Ioo (0:ℝ) ε}
      from ⟨rp,radLess ep h2⟩)] with w hw
    have m:=transport w.1 hw (0,D.P.eval (-w.2.1) w.2.2) w.2.1
    have angle:D.P.eval w.2.1 (D.P.eval (-w.2.1) w.2.2)=w.2.2:=by rw [←D.P.add,add_neg_cancel,D.P.zero]
    rw [←scalar]
    change J (w.1,((0:ℝ)+w.2.1,D.P.eval w.2.1 (D.P.eval (-w.2.1) w.2.2))) =
      H.flow.eval (orientedStationaryTime up w.2.1) (J (w.1,0,D.P.eval (-w.2.1) w.2.2)) at m
    rw [zero_add,angle] at m
    exact m.symm
  obtain ⟨f,inv,_,_,_,_,_⟩:=
    the_genuine_four_dimensional_positive_material_exponential_room_of_an_original_end_gives_both_smooth_directions_of_its_true_radial_and_angular_quotient_chart_and_the_literal_physical_inverse_radius
      H D.P (orientedStationaryTime up 1) J U B r y bs uz exactJ (full _ uz).1 (full _ uz).2 ps ref law
  obtain ⟨_,forward,back,_,_⟩:=
    the_counted_original_logarithmic_radius_and_angle_are_exactly_the_two_smooth_coordinates_of_this_material_reference_at_every_covered_point
      D t e et eread a h1 y B bs values f inv
  exact ⟨forward,back⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_log_orbit_chart_is_smooth_deep_inside_every_already_normalized_counted_ordinary_writer
