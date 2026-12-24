import C30RSeatEndsActualFiniteCountAtEveryDeepOrbit
import Mathlib.Topology.IsLocalHomeomorph
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The component is the actual compact connected edge inherited from the original
section. Compact escape of its material zero-time reference, not an independently
postulated collar or an attached copy of its missing boundary, gives a closed
image for every closed deep tail in the whole old quotient. Finite radial annuli
and connectedness of each strictly deeper open image are retained at the same time.
This precedes the count and does not require the reference to be globally one-to-one. -/
theorem each_actual_compact_labelled_reference_in_the_original_orbit_space_has_closed_inner_tails_compact_physical_annuli_and_connected_open_deeper_sides_before_any_count
    {H:ClassificationInput (M:=M) (S:=S)}{R:OriginalC30RSignedDegreeSection H}
    {c:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R c):
    (∀(u v:ℝ),0<u → u≤v → v<D.a → IsCompact (D.b '' {z | u≤z.1.val ∧ z.1.val≤v})) ∧
    (∀(v:ℝ),0<v → v<D.a → IsClosed (D.b '' {z | z.1.val≤v})) ∧
    (∀(v:ℝ),0<v → v<D.a → IsConnected (D.b '' {z | z.1.val<v}) ∧ IsOpen (D.b '' {z | z.1.val<v})) := by
  classical
  let Q:=OrbitSpace H.flow H.outside
  letI :T2Space Q:=H.actualOutsideOrbitT2
  letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI :LocallyCompactSpace Q:=ChartedSpace.locallyCompactSpace (H:=SpaceModel) _
  obtain ⟨l,cl⟩:=c.property
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  letI :CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cl ▸ (parts.2.1 l).2.1)
  letI :ConnectedSpace ↥c.val:=Subtype.connectedSpace (cl ▸ isConnected_connectedComponent)
  have ann(u v:ℝ)(pos:0<u)(_:u≤v)(fit:v<D.a):IsCompact (D.b '' {z | u≤z.1.val ∧ z.1.val≤v}):=by
    let liftR:=fun t:↥(Icc u v)=>(⟨t.val,pos.trans_le t.property.1,t.property.2.trans_lt fit⟩:Ioo (0:ℝ) D.a)
    let read:=fun z:↥(Icc u v)×↥c.val=>D.b (liftR z.1,z.2)
    have rc:Continuous liftR:=continuous_subtype_val.subtype_mk _
    have cont:Continuous read:=D.continuous.comp ((rc.comp continuous_fst).prodMk continuous_snd)
    have eq:D.b '' {z | u≤z.1.val ∧ z.1.val≤v}=range read:=by
      ext p;constructor
      · rintro ⟨z,h,rfl⟩;exact ⟨(⟨z.1.val,h⟩,z.2),rfl⟩
      · rintro ⟨z,rfl⟩;exact ⟨(liftR z.1,z.2),z.1.property,rfl⟩
    rw [eq];exact isCompact_range cont
  refine ⟨ann,?_,?_⟩
  · intro v pos fit
    let tail:=D.b '' {z | z.1.val≤v}
    change IsClosed tail
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro q nq
    obtain ⟨K,ck,kn⟩:=exists_compact_mem_nhds q
    obtain ⟨ε,ep,miss⟩:=D.escape K ck
    let δ:=min ε v
    have dp:0<δ:=lt_min ep.1 pos
    let ring:=D.b '' {z | δ≤z.1.val ∧ z.1.val≤v}
    have cr:IsClosed ring:=(ann δ v dp (min_le_right _ _) fit).isClosed
    have qr:q∉ring:=by rintro ⟨z,h,rfl⟩;exact nq ⟨z,h.2,rfl⟩
    filter_upwards [kn,cr.isOpen_compl.mem_nhds qr] with x xK xn
    rintro ⟨z,h,rfl⟩
    rcases lt_or_ge z.1.val δ with small | large
    · exact miss z.1 (small.trans_le (min_le_left _ _)) z.2 xK
    · exact xn ⟨z,⟨large,h⟩,rfl⟩
  · intro v pos fit
    let liftR:=fun s:↥(Ioo (0:ℝ) v)=>(⟨s.val,s.property.1,s.property.2.trans fit⟩:Ioo (0:ℝ) D.a)
    let f:=fun z:↥(Ioo (0:ℝ) v)×↥c.val=>D.b (liftR z.1,z.2)
    have rc:Continuous liftR:=continuous_subtype_val.subtype_mk _
    have fc:Continuous f:=D.continuous.comp ((rc.comp continuous_fst).prodMk continuous_snd)
    letI :ConnectedSpace ↥(Ioo (0:ℝ) v):=Subtype.connectedSpace (isConnected_Ioo pos)
    have eq:D.b '' {z | z.1.val<v}=range f:=by
      ext q;constructor
      · rintro ⟨z,h,rfl⟩;exact ⟨(⟨z.1.val,z.1.property.1,h⟩,z.2),rfl⟩
      · rintro ⟨z,rfl⟩;exact ⟨(liftR z.1,z.2),z.1.property.2,rfl⟩
    refine ⟨eq ▸ isConnected_range fc,?_⟩
    have loc:IsLocalHomeomorph D.b:=by
      intro x
      obtain ⟨a,ax,_,same⟩:=D.native x
      exact ⟨a,ax,funext (fun u=>(same u).symm)⟩
    exact loc.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_actual_compact_labelled_reference_in_the_original_orbit_space_has_closed_inner_tails_compact_physical_annuli_and_connected_open_deeper_sides_before_any_count
