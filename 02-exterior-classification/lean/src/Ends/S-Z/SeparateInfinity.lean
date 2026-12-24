import C30RSeatEndsRealizedByLabels
import TOD6_OTHER_END_ACTUAL_SELECTED_CLOSED_TAIL_AMBIENT_R3
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- A sufficiently far original sphere, as a compact set in the actual
quotient, separates the distinguished end so completely that every point
of the actual section above its exterior component is in the ambiently
closed physical AF tail.  In particular no finite edge label reads that end. -/
theorem no_finite_physical_label_reads_the_distinguished_end
    {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H) (d:TopologicalEnd (OrbitSpace H.flow H.outside))
    (isAF:IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι d):
    ∃K:Comp (OrbitSpace H.flow H.outside),∀l:edgeOf R.sectionSet,l.val∉limitsOver R.sectionSet (d.side K) := by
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
  obtain ⟨q,qk,side⟩ := d.component K
  have sidePc : IsPreconnected (d.side K) := side.symm ▸ isPreconnected_connectedComponentIn
  have outsideK : d.side K ⊆ K.valᶜ := side.symm ▸ connectedComponentIn_subset _ _
  obtain ⟨m,hm⟩ := isAF K
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel (max m r)
  let u:H.FarLabel := ⟨x,R.radius.trans (hrR.trans ((le_max_right _ _).trans_lt hx))⟩
  obtain ⟨inside,inSide⟩ := hm x ((le_max_left _ _).trans_lt hx)
  have tside : H.actualTailQuotient u ∈ d.side K := by
    change H.actualOrbitProjection (H.actualTailCut u).val ∈ d.side K
    have eq : (H.actualTailCut u).val=(⟨H.selectedEnd.ι x,inside⟩:H.outside) := Subtype.ext (H.actualTailCut_val u)
    rw [eq]
    exact inSide
  have sideV : d.side K ⊆ V := sidePc.subset_left_of_subset_union Vo Ac.isOpen_compl
    (disjoint_left.mpr (fun _ hv ha=>ha (va hv))) (outsideK.trans split)
    ⟨H.actualTailQuotient u,tside,⟨u,(le_max_right _ _).trans_lt hx,rfl⟩⟩
  let V₀:=H.actualTailQuotient '' {u:H.FarLabel|R.R<‖u.val‖}
  obtain ⟨_,_,_,T,proj,inv,_⟩:=R.remote
  have pre (p:G)(hp:π p∈d.side K) : phys p∈P := by
    obtain ⟨y,hy,eq⟩ := sideV hp
    change r<‖y.val‖ at hy
    have inV₀ : π p∈V₀ := ⟨y,hrR.trans hy,eq⟩
    let w : π ⁻¹' V₀ := ⟨p,inV₀⟩
    have qval : (T w).val = H.actualTailQuotient y := (proj w).trans eq.symm
    have rr := inv y (hrR.trans hy) (T w) qval
    rw [T.symm_apply_apply] at rr
    exact ⟨y.val,hy.le,((congrArg Subtype.val rr).trans (H.actualTailCut_val y)).symm⟩
  refine ⟨K,?_⟩
  intro l hl
  have physClosed : IsClosed (OriginalExteriorSideGerm.point ⁻¹' P : Set (ActualS1OriginalLabel H)) :=
    Pclosed.preimage OriginalExteriorSideGerm.point_continuous
  have lp : l.val.point ∈ P := by
    apply closure_minimal _ physClosed hl
    rintro a ⟨p,⟨pg,side⟩,pa⟩
    change a.point∈P
    rw [←pa]
    exact pre ⟨p,pg⟩ side
  obtain ⟨y,hy,eq⟩:=lp
  let v:H.FarLabel := ⟨y,R.radius.trans (hrR.trans_le hy)⟩
  exact l.property.2 (((H.actualTailCut_val v).trans eq) ▸ (H.actualTailCut v).val.property)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.no_finite_physical_label_reads_the_distinguished_end
