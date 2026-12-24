import C30RSeatEndsOrdinaryAction
import C30RSeatEndsActualCornerAction
import C30RSeatEndsOuterOrbit
open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The same physical atlas which accounts for all actual ends also
carries the original ordinary all-time action or a registered two-axis
corner action. A single real compact quotient rim gives the entire AF
complement component, with exactly one inverse section sheet there. -/
theorem original_all_ends_with_stationary_generator_geometry
    (H:ClassificationInput (M:=M) (S:=S))(hc:H.OriginalMarkedCofinalCore) :
    letI : T2Space M := H.hausdorff
    letI : SecondCountableTopology M := H.secondCountable
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∃ R:OriginalC30RSignedDegreeSection H,
      ExactOriginalOrientedDegree R ∧
      Surjective (fun p:R.sectionSet=>H.actualOrbitProjection p.val) ∧
      ∃ d:TopologicalEnd (OrbitSpace H.flow H.outside),
        IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι d ∧
        Finite (InnerEnds H.flow H.outside d) ∧
        (∃(r:ℝ)(K:Comp (OrbitSpace H.flow H.outside)),R.R<r ∧
          d.side K=H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖} ∧
          ∀w∈d.side K,∃!p:R.sectionSet,H.actualOrbitProjection p.val=w) ∧
        ∃ (f:edgeComponents R.sectionSet → InnerEnds H.flow H.outside d)
          (D:∀l:edgeOf R.sectionSet,ActualDistinguishedSectionFiniteDisk R.sectionSet l)
          (t:Finset (edgeOf R.sectionSet)),
          Surjective f ∧ (∀l,∃j∈t,l∈(D j).chart.source) ∧
          (∀c (l:edgeOf R.sectionSet),l∈c.val→∀K,l.val∈limitsOver R.sectionSet ((f c).val.side K)) ∧
          (∀l:edgeOf R.sectionSet,l.val.point∈H.HplusClosed∩H.HminusClosed →
            SamePhysicalCornerAction (edgeOf R.sectionSet) l.val) ∧
          ∀c:edgeComponents R.sectionSet,
            (∃up:Bool,PhysicalOrdinaryComponentAction R c up) ∨
            ∃l∈c.val,SamePhysicalCornerAction (edgeOf R.sectionSet) l.val ∧
              ∃ A:H.ActualDoubleAxisMark l.val,A.room.samePhysicalRegularMaximalSectionMarkedFaceRead A.side := by
  classical
  let _ : T2Space M := H.hausdorff
  let _ : SecondCountableTopology M := H.secondCountable
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨R,degree,onto,d,isAF,finite,f,D,_,t,sur,_,cover,read,_⟩:=
    original_degree_and_all_inner_ends_in_one_physical_angular_atlas H hc
  obtain ⟨r,K,lr,side,old,_⟩:=the_entire_distinguished_end_component_has_one_original_sheet R d isAF
  refine ⟨R,degree,onto,d,isAF,finite,⟨r,K,lr,side,old⟩,f,D,t,sur,cover,read,
    fun l db=>actual_R20_corner_label_has_original_stationary_action_and_both_affine_origins R l db,?_⟩
  intro c
  rcases every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R c with h|⟨up,ord⟩
  · obtain ⟨l,lc,db⟩:=h
    exact Or.inr ⟨l,lc,actual_R20_corner_label_has_original_stationary_action_and_both_affine_origins R l db,
      original_corner_label_on_the_same_end_has_real_geometric_and_flux_traces R l db⟩
  · exact Or.inl ⟨up,sign_pure_physical_component_has_smooth_all_time_generator_action R c up ord⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.original_all_ends_with_stationary_generator_geometry
