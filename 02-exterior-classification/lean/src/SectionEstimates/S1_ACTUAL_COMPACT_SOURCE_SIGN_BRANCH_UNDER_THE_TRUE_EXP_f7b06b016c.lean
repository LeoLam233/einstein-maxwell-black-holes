import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_AUXILIARY_EXP_SUPPORT_RADIUS_PRESERVES_ANY_COMPACT_PHYSICAL_ROOM
import TOD4_TOD5_S1_ACTUAL_SAME_SOURCE_OVERLAP_FORCES_AGREEMENT_OF_TRUE_LOCAL_PROJECTION_INVERSES

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A compact old sign marker has a genuine source buffer against
radial averaging. Its projection may coincide with that of the
opposite sign in another label; only the original inverse is used. -/
theorem ClassificationInput.actualS1_true_displacements_over_compact_sign_markers_stay_in_their_own_source_band
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (p : M) (R : ActualS1AuxiliaryBorelRoom H V O p)
    (π : X→M) (πc : Continuous π) (E : OpenPartialHomeomorph X M) (EP : EqOn π E E.source)
    (A F : Set X) (Ac : IsCompact A) (Fo : IsOpen F) (AF : A⊆F)
    (AR : A⊆E.source∩π ⁻¹' R.ambient) :
    ∃ δ>0,∀ x∈A,∀ v : SpaceTimeModel,‖v‖≤δ →
      let e := extChartAt STModel p
      let y := e.symm (R.A.exp (e (π x),v))
      (e (π x),v)∈R.A.domain ∧ y∈E.target ∧ E.symm y∈F := by
  let e := extChartAt STModel p
  let Y : Set M := E '' (E.source∩F)
  have Yo : IsOpen Y := E.isOpen_image_of_subset_source (E.open_source.inter Fo) inter_subset_left
  let L := e '' (π '' A)
  have eS : π '' A⊆e.source := by
    rintro _ ⟨x,X,rfl⟩
    exact (AR X).2.1
  have Lc : IsCompact L := (Ac.image πc).image_of_continuousOn ((continuousOn_extChartAt p).mono eS)
  have LK : L⊆R.K := by
    rintro _ ⟨_,⟨x,X,rfl⟩,rfl⟩
    exact R.UK (AR X).2.2
  have LY : MapsTo e.symm L Y := by
    rintro _ ⟨_,⟨x,X,rfl⟩,rfl⟩
    rw [e.left_inv (AR X).2.1]
    exact ⟨x,⟨(AR X).1,AF X⟩,(EP (AR X).1).symm⟩
  obtain ⟨δ,δ0,Hδ⟩ := H.actualS1_true_auxiliary_exp_preserves_compact_native_room_for_one_radius
    V O Oo KT VS p R L Lc LK Y Yo LY
  refine ⟨δ,δ0,fun x X v V'=>?_⟩
  obtain ⟨dom,Y'⟩ := Hδ (e (π x)) ⟨π x,⟨x,X,rfl⟩,rfl⟩ v V'
  refine ⟨dom,?_⟩
  obtain ⟨w,W,E'⟩ := Y'
  change e.symm (R.A.exp (e (π x),v))∈E.target∧E.symm (e.symm (R.A.exp (e (π x),v)))∈F
  rw [←E',E.left_inv W.1]
  exact ⟨E.map_source W.1,W.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_displacements_over_compact_sign_markers_stay_in_their_own_source_band
