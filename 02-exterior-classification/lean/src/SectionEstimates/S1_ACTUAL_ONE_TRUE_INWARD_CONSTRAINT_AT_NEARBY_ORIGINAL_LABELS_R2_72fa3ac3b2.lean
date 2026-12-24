import TOD4_TOD5_S1_ACTUAL_EACH_ORIGINAL_LABEL_HAS_OWN_PHYSICAL_CUTOFF_IN_ANY_WINDOW_R4
import TOD4_TOD5_S1_ACTUAL_ONE_NATIVE_INWARD_VECTOR_PAYS_EVERY_ACTIVE_FACE_IN_A_WHOLE_TRUE_NEIGHBOURHOOD_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

omit [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- The persistent window of one original branch carries that very
same within-germ at every nearby label in the window. -/
theorem original_actual_persistent_one_side_window_preserves_its_exact_filter
    (E U V W : Set M) (read : ∀ p∈U,∃ B : OriginalLocalExteriorBranchPair E p,B.pos=V∧B.neg=W)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels E))
    (X : l∈OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) U V) :
    l.germ=𝓝[V] l.point := by
  change l.point∈U ∧ V∈l.germ at X
  obtain ⟨B,R,_⟩ := read l.point X.1
  rcases original_local_exterior_any_label_equals_one_of_two_actual_germs E l.point B l rfl with G|G
  · simpa only [R] using G.2
  · have h : B.pos∈𝓝[B.neg] l.point := by rw [←G.2,R]; exact X.2
    have z : (∅:Set M)∈𝓝[B.neg] l.point := by
      rw [←Set.disjoint_iff_inter_eq_empty.mp B.disjoint_sides]
      exact inter_mem h self_mem_nhdsWithin
    let _ : NeBot (𝓝[B.neg] l.point) := mem_closure_iff_nhdsWithin_neBot.mp G.1
    exact (Filter.empty_notMem (𝓝[B.neg] l.point) z).elim

set_option maxHeartbeats 1900000 in
/-- One active smooth inward vector at a specified original label
is valid uniformly in an actual open label neighborhood. Every
neighbor in that same branch reads the very same signed exterior
functions, and a zero constraint there still has a strict positive
derivative along this fixed native vector. -/
theorem ClassificationInput.actualS1_original_native_inward_room_and_constraints_persist_at_all_nearby_same_side_labels
    (H : ClassificationInput (M:=M) (S:=S)) {I : Type*} [Finite I]
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (d : I→SpaceTimeModel→ℝ) (u : SpaceTimeModel) :
    let e := extChartAt STModel l.point
    let z := e l.point
    let P : Set M := {y | ∀ i,0<d i (e y)}
    l.germ=𝓝[P] l.point →
    (∀ i,ContDiffAt ℝ 1 (d i) z) → (∀ i,0≤d i z) →
    (∀ i,d i z=0→0<fderiv ℝ (d i) z u) →
    ∃ (O : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))) (η : ℝ),
      IsOpen O ∧ l∈O ∧ 0<η ∧
      ∀ k∈O,k.point∈e.source ∧ k.germ=𝓝[P] k.point ∧
        ∀ i,ContDiffAt ℝ 1 (d i) (e k.point) ∧ 0≤d i (e k.point) ∧
          (d i (e k.point)=0→η≤fderiv ℝ (d i) (e k.point) u) := by
  intro e z P root DS DP DV
  obtain ⟨η,η0,N,No,zN,NR⟩ :=
    actualS1_same_fixed_native_column_stays_uniformly_inward_for_every_incident_face d z u DS DP DV
  obtain ⟨D⟩ := H.original_exterior_actual_atlas_window_at_all_closure
    (original_actual_side_germ_base_point_in_exterior_closure H.outside l)
  have es : l.point∈e.source := mem_extChartAt_source _
  have room (V W : Set M) (Vo : IsOpen V)
      (rd : ∀ p∈D.U,∃ B : OriginalLocalExteriorBranchPair H.outside p,B.pos=V∧B.neg=W)
      (L : l∈OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) D.U V) :
      ∃ (O : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))) (η : ℝ),
        IsOpen O ∧ l∈O ∧ 0<η ∧
        ∀ k∈O,k.point∈e.source ∧ k.germ=𝓝[P] k.point ∧
          ∀ i,ContDiffAt ℝ 1 (d i) (e k.point) ∧ 0≤d i (e k.point) ∧
            (d i (e k.point)=0→η≤fderiv ℝ (d i) (e k.point) u) := by
    have same := original_actual_persistent_one_side_window_preserves_its_exact_filter H.outside D.U V W rd l L
    have eq : V=ᶠ[𝓝 l.point] P := nhdsWithin_eq_iff_eventuallyEqSet.mp (same.symm.trans root)
    obtain ⟨A,Aeq,Ao,Al⟩ := _root_.mem_nhds_iff.mp eq
    let Z : Set M := A ∩ (e.source∩e ⁻¹' N)
    have Zo : IsOpen Z := Ao.inter
      ((continuousOn_extChartAt l.point).isOpen_inter_preimage (isOpen_extChartAt_source l.point) No)
    let O : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :=
      (OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) D.U V) ∩
        OriginalExteriorSideGerm.point ⁻¹' Z
    have Oo : IsOpen O := (OriginalExteriorSideGerm.isOpen_side_window _ _ D.openU Vo).inter
      (Zo.preimage OriginalExteriorSideGerm.point_continuous)
    refine ⟨O,η,Oo,⟨L,Al,es,zN⟩,η0,?_⟩
    intro k K
    have ks : k.point∈e.source := K.2.2.1
    have kp : k.germ=𝓝[P] k.point := by
      rw [original_actual_persistent_one_side_window_preserves_its_exact_filter H.outside D.U V W rd k K.1]
      apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
      filter_upwards [Ao.eventually_mem K.2.1] with y Y
      exact Aeq Y
    refine ⟨ks,kp,fun i=>?_⟩
    obtain ⟨S,B⟩ := NR (e k.point) K.2.2.2 i
    have A : ContinuousAt (d i∘e) k.point :=
      S.continuousAt.comp ((continuousOn_extChartAt l.point).continuousAt ((isOpen_extChartAt_source l.point).mem_nhds ks))
    let _ : NeBot k.germ := k.germ_neBot
    have T : Tendsto (d i∘e) k.germ (𝓝 (d i (e k.point))) :=
      A.tendsto.mono_left (by rw [kp]; exact nhdsWithin_le_nhds)
    have B' : ∀ᶠ y in k.germ,0≤(d i∘e) y := by
      rw [kp]
      have P0 : ∀ᶠ y in 𝓝[P] k.point,y∈P := self_mem_nhdsWithin
      exact P0.mono (fun _ R=>(R i).le)
    refine ⟨S,ge_of_tendsto T B',fun Z=>B.resolve_left ?_⟩
    rw [Z]
    exact not_le_of_gt η0
  obtain ⟨B,R,S⟩ := D.pairing l.point D.center
  rcases original_actual_persistent_two_labels_cover_entire_projection_window
    H.outside D.U D.V D.W D.pairing D.center with L|L
  · exact room D.V D.W (R ▸ B.pos_open) D.pairing L
  · have swap (p : M) (X : p∈D.U) : ∃ J : OriginalLocalExteriorBranchPair H.outside p,
        J.pos=D.W ∧ J.neg=D.V := by
      obtain ⟨J,A,B⟩ := D.pairing p X
      exact ⟨J.swap,B,A⟩
    exact room D.W D.V (S ▸ B.neg_open) swap L

end
end EMClassification
#print axioms EMClassification.original_actual_persistent_one_side_window_preserves_its_exact_filter
#print axioms EMClassification.ClassificationInput.actualS1_original_native_inward_room_and_constraints_persist_at_all_nearby_same_side_labels
