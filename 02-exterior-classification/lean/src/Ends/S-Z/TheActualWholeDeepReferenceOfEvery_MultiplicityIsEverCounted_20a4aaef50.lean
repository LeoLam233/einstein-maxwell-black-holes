import C30RSeatEndsOriginalSourceRosterAtTheTrueCore
import C30RSeatEndsOuterOrbit
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The remote tail is not a compact set, so compact escape on its own cannot
exclude it.  Use the original S₁ far sheet, its physical closed image, and the
compact separating sphere instead.  The full actual inner reference image is
connected before counting.  Arbitrarily deep original section events near
the very same separated mark are outside the closed physical AF tail,
so the whole inner image is on the other side of the sphere. -/
theorem the_same_genuine_source_packet_and_its_separated_mark_exclude_the_entire_closed_remote_end_from_all_sufficiently_deep_reference_points_without_a_degree_or_uniform_height_hypothesis
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H) :
    ∃ r>R.R,
      let A:=H.actualTailQuotient '' {u:H.FarLabel | r≤‖u.val‖}
      let V:=H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖}
      IsClosed A ∧ IsOpen V ∧ ∀(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c),
        ∃ t∈Ioo (0:ℝ) D.use, ∀s:↥(Ioo (0:ℝ) D.a),s.val<t→∀y:↥c.val,D.b (s,y)∉A := by
  classical
  let Q := OrbitSpace H.flow H.outside
  let G := R.sectionSet
  let π := fun p:G=>H.actualOrbitProjection p.val
  let phys := fun p:G=>p.val.val
  obtain ⟨r₀,rH,closed⟩ := H.other_end_actual_selected_closed_tail_is_closed_in_ambient
  let r := max r₀ R.R + 1
  have hr₀ : r₀ < r := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hrR : R.R < r := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  let P := H.selectedEnd.ι '' {x:SpaceModel|r≤‖x‖}
  have Pclosed : IsClosed P := closed r hr₀.le
  have pcont : Continuous phys := continuous_subtype_val.comp continuous_subtype_val
  let A : Set Q := H.actualTailQuotient '' {u:H.FarLabel|r≤‖u.val‖}
  have Aeq : π '' (phys ⁻¹' P) = A := by
    apply Subset.antisymm
    · rintro q ⟨p,⟨y,hy,hp⟩,rfl⟩
      let u:H.FarLabel := ⟨y,R.radius.trans (hrR.trans_le hy)⟩
      exact ⟨u,hy,congrArg H.actualOrbitProjection (Subtype.ext ((H.actualTailCut_val u).trans hp))⟩
    · rintro q ⟨u,hu,rfl⟩
      have ut : (H.actualTailCut u).val∈G := R.tail ⟨u.val,hrR.trans_le hu,(H.actualTailCut_val u).symm⟩
      exact ⟨⟨(H.actualTailCut u).val,ut⟩,⟨u.val,hu,(H.actualTailCut_val u).symm⟩,rfl⟩
  have Ac : IsClosed A := Aeq ▸ R.proper.isClosedMap _ (Pclosed.preimage pcont)
  let V : Set Q := H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖}
  have Vo : IsOpen V := H.actualTailQuotient_openEmbedding.isOpenMap _
    (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val))
  have va : V⊆A := by
    rintro _ ⟨u,hu,rfl⟩
    change r<‖u.val‖ at hu
    exact ⟨u,hu.le,rfl⟩
  let sphereR := sphere (0:SpaceModel) r
  have sc : IsCompact sphereR := isCompact_sphere _ _
  let _ : CompactSpace sphereR := isCompact_iff_compactSpace.mp sc
  have boundaryNorm (y:sphereR) : ‖y.val‖=r := by
    have sy:=y.property
    change dist y.val 0=r at sy
    simpa only [dist_zero_right] using sy
  let lift : sphereR → H.FarLabel := fun y=>⟨y.val,(boundaryNorm y).symm ▸ R.radius.trans hrR⟩
  have lc : Continuous lift := continuous_subtype_val.subtype_mk _
  let K : Comp Q := ⟨range (H.actualTailQuotient ∘ lift),isCompact_range (H.actualTailQuotient_openEmbedding.continuous.comp lc)⟩
  have split : K.valᶜ ⊆ V ∪ Aᶜ := by
    intro q qk
    by_cases h:q∈A
    · left
      obtain ⟨u,hu,rfl⟩ := h
      change r≤‖u.val‖ at hu
      rcases lt_or_eq_of_le hu with deep | equal
      · exact ⟨u,deep,rfl⟩
      · exfalso
        have us : u.val∈sphereR := by change dist u.val 0=r;rw [dist_zero_right,equal]
        exact qk ⟨⟨u.val,us⟩,rfl⟩
    · exact Or.inr h
  let V₀:=H.actualTailQuotient '' {u:H.FarLabel|R.R<‖u.val‖}
  obtain ⟨_,_,_,T,proj,inv,_⟩:=R.remote
  have pre (p:G)(hp:π p∈A) : phys p∈P := by
    obtain ⟨y,hy,eq⟩ := hp
    change r≤‖y.val‖ at hy
    have inV₀ : π p∈V₀ := ⟨y,hrR.trans_le hy,eq⟩
    let w : π ⁻¹' V₀ := ⟨p,inV₀⟩
    have qval : (T w).val = H.actualTailQuotient y := (proj w).trans eq.symm
    have rr := inv y (hrR.trans_le hy) (T w) qval
    rw [T.symm_apply_apply] at rr
    exact ⟨y.val,hy,((congrArg Subtype.val rr).trans (H.actualTailCut_val y)).symm⟩
  refine ⟨r,hrR,Ac,Vo,?_⟩
  intro c D
  obtain ⟨l,cl⟩:=c.property
  have mark:l∈c.val:=cl ▸ mem_connectedComponent
  let y₀:↥c.val:=⟨l,mark⟩
  letI : PreconnectedSpace ↥c.val := isPreconnected_iff_preconnectedSpace.mp (cl ▸ isPreconnected_connectedComponent)
  obtain ⟨t,ht,avoids⟩:=D.escape K.val K.property
  refine ⟨t,ht,?_⟩
  letI : PreconnectedSpace ↥(Ioo (0:ℝ) t) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let liftR : ↥(Ioo (0:ℝ) t) → ↥(Ioo (0:ℝ) D.a) := fun s=>⟨s.val,s.property.1,s.property.2.trans_le (ht.2.le.trans D.bound)⟩
  let b := fun z:↥(Ioo (0:ℝ) t)×↥c.val=>D.b (liftR z.1,z.2)
  have liftc : Continuous liftR := continuous_subtype_val.subtype_mk _
  have bc : Continuous b := D.continuous.comp ((liftc.comp continuous_fst).prodMk continuous_snd)
  let B:=range b
  have Bcon : IsPreconnected B:=isPreconnected_range bc
  have Bsplit:B⊆V∪Aᶜ:=by
    rintro _ ⟨z,rfl⟩
    exact split (avoids (liftR z.1) z.1.property.2 z.2)
  have avoidMark:l.val.point∉P:=by
    rintro ⟨z,hz,eq⟩
    let w:H.FarLabel:=⟨z,R.radius.trans (hrR.trans_le hz)⟩
    exact l.property.2 (((H.actualTailCut_val w).trans eq) ▸ (H.actualTailCut w).val.property)
  have nearP : ∀ᶠ z:ActualS1OriginalLabel H in 𝓝 l.val,z.point∉P :=
    OriginalExteriorSideGerm.point_continuous.continuousAt.preimage_mem_nhds (Pclosed.isOpen_compl.mem_nhds avoidMark)
  have loc:=(D.labelCoverage y₀ t ht.1).and nearP
  obtain ⟨k,cut,within⟩:=mem_closure_iff_nhds.mp l.property.1 _ loc
  obtain ⟨p,ps,point⟩:=within
  obtain ⟨z,small,allowed,physical⟩:=cut.1 p point.symm ps
  have belongs:π ⟨p,ps⟩∈B:=by
    refine ⟨(⟨z.1.val,z.1.property.1,small⟩,D.P.eval (-(D.h (z.1.val,z.2))) z.2),?_⟩
    change D.b _ = H.actualOrbitProjection p
    rw [←physical]
    exact (D.present z allowed).2.symm
  have witness:π ⟨p,ps⟩∉A:=by
    intro inside
    apply cut.2
    rw [←point]
    exact pre ⟨p,ps⟩ inside
  have separate : Disjoint Aᶜ V := disjoint_left.mpr (fun _ outside v=>outside (va v))
  have only : B⊆Aᶜ := Bcon.subset_left_of_subset_union Ac.isOpen_compl Vo separate
    (Bsplit.trans (by rw [union_comm])) ⟨π ⟨p,ps⟩,belongs,witness⟩
  intro s st y
  apply only
  exact ⟨(⟨s.val,s.property.1,st⟩,y),rfl⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_genuine_source_packet_and_its_separated_mark_exclude_the_entire_closed_remote_end_from_all_sufficiently_deep_reference_points_without_a_degree_or_uniform_height_hypothesis
