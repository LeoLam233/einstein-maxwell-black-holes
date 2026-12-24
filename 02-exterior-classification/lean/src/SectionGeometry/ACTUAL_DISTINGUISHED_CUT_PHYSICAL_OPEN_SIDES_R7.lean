import TOD4_S1_ACTUAL_PHYSICAL_CUT_NATIVE_ROOM_OVERLAP_R4
import TOD4_S1_ACTUAL_DISTINGUISHED_CUT_COMPONENT_NATIVE_GERM
import DOC_ACTUAL_SIMPLY_CONNECTED_R2
import TOD4_ACTUAL_ORIENTATION_SHEETS_R5

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Each actual point of the distinguished old cut uses the very
same ambient embedded old cut, restricted to its native connected
germ in the original DOC. -/
theorem ClassificationInput.actualS1_distinguished_cut_has_cooriented_physical_room
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (x : H.cutComponent a) :
    ∃ (I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion))
      (U : Set H.outside), IsOpen U ∧ x.val∈U ∧
      (∀ y∈U,y.val∈I.U) ∧
      ∀ y∈U,y∈H.cutComponent a↔I.clock y.val=0 := by
  have X : x.val∈H.cutInExterior := connectedComponentIn_subset _ _ x.property
  obtain ⟨s,hs⟩ := X
  obtain ⟨e,I,Io,M,D,T,Z,J⟩ := H.actualS1_old_original_cut_produces_cooriented_native_room s
  let G : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion) :=
    ⟨H.cut.inclusion s,e,I,Io,M,D,T,Z,J⟩
  have xI : x.val.val∈G.U := hs ▸ M
  have N : ∀ᶠ y in 𝓝 x.val,y.val∈G.U ∧
      (y∈H.cutComponent a↔y.val∈range H.cut.inclusion) := by
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually (G.o.eventually_mem xI),
      H.actualS1_distinguished_cut_component_same_native_germ a x.val x.property] with y Y K
    exact ⟨Y,K⟩
  obtain ⟨U,UR,Uo,UX⟩ := mem_nhds_iff.mp N
  refine ⟨G,U,Uo,UX,(fun y Y=>(UR Y).1),?_⟩
  intro y Y
  exact (UR Y).2.trans (G.eq0 _ (UR Y).1)

/-- The coorientation cover is defined on the real simply
connected DOC, not on a separately asserted stationary product
on which the physical cut might fail to be closed. -/
theorem ClassificationInput.actualS1_distinguished_cut_produces_global_coorientation_cover
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (A : a∈H.cutInExterior) :
    Nonempty (ActualS1OriginalCoorientedCutCharts H.outside (H.cutComponent a)) := by
  classical
  choose I U Uo UI UM Z using H.actualS1_distinguished_cut_has_cooriented_physical_room a
  let d := fun i : H.cutComponent a=>fun x : H.outside=>(I i).clock x.val
  have C : ∀ i, ContinuousOn (d i) (U i) := fun i=>
    (I i).continuousOn_clock.comp continuous_subtype_val.continuousOn (UM i)
  have Side (i j : H.cutComponent a) (x : H.outside) (X : x∈U i∩U j)
      (XS : x∈H.cutComponent a) : ∀ᶠ y in 𝓝 x,(0<d i y↔0<d j y) := by
    have A' : x.val∈range H.cut.inclusion := connectedComponentIn_subset H.cutInExterior a XS
    have L : ∀ᶠ y in 𝓝 x.val,(0<(I i).clock y↔0<(I j).clock y) :=
      (I i).agrees_on_future_side (I j) x.val (UM i x X.1) (UM j x X.2) A'
    have T : Tendsto (Subtype.val : H.outside→M) (𝓝 x) (𝓝 x.val) :=
      continuous_subtype_val.continuousAt.tendsto
    exact T.eventually L
  exact actualS1_actual_cooriented_cover_from_native_cut_rooms (H.cutComponent a)
    (H.cutComponent_closed a A) U Uo UI d C Z Side

/-- The two physical open sides of the distinguished original cut
are produced by its actual cooriented charts and the true simple
connectivity of this same DOC. -/
theorem ClassificationInput.actualS1_distinguished_cut_has_two_true_open_sides
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (A : a∈H.cutInExterior) :
    ∃ (K : ActualS1OriginalCoorientedCutCharts H.outside (H.cutComponent a))
      (P F : Set H.outside), IsOpen P ∧ IsOpen F ∧ Disjoint P F ∧ Disjoint P (H.cutComponent a) ∧
      Disjoint F (H.cutComponent a) ∧ P∪F∪H.cutComponent a=univ ∧
      ∀ i x,x∈K.U i→x∈H.cutComponent a→∀ᶠ y in 𝓝 x,
        ((y∈P↔K.d i y<0) ∧ (y∈F↔0<K.d i y)) := by
  let _ : LocallyPathConnectedSpace H.outside := actualOutside_locallyPathConnected H
  let _ : SimplyConnectedSpace H.outside := H.actualOutside_simplyConnected
  let _ : PreconnectedSpace (H.cutComponent a) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  obtain ⟨K⟩ := H.actualS1_distinguished_cut_produces_global_coorientation_cover a A
  obtain ⟨P,F,PF⟩ :=
    K.original_cut_has_two_actual_open_sides (H.cutComponent_closed a A) ⟨a,mem_connectedComponentIn A⟩
  exact ⟨K,P,F,PF⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_distinguished_cut_has_cooriented_physical_room
#print axioms EMClassification.ClassificationInput.actualS1_distinguished_cut_produces_global_coorientation_cover
#print axioms EMClassification.ClassificationInput.actualS1_distinguished_cut_has_two_true_open_sides