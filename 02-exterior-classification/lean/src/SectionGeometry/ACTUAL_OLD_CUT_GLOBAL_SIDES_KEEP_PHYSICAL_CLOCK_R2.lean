import TOD4_S1_ACTUAL_DISTINGUISHED_CUT_PHYSICAL_OPEN_SIDES_R7
import TOD4_S1_ACTUAL_COORIENTED_COVER_KEEPS_NATIVE_ROOMS_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The same DOC's negative/future open sets have the announced signs
in attached actual original Lorentz rooms, not just some continuous
defining functions with no coorientation derivative. -/
theorem ClassificationInput.actualS1_old_cut_global_sides_keep_same_future_clocks
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (A : a∈H.cutInExterior) :
    let C := H.cutComponent a
    ∃ (P F : Set H.outside), IsOpen P ∧ IsOpen F ∧ Disjoint P F ∧
      Disjoint P C ∧ Disjoint F C ∧ P∪F∪C=univ ∧
      ∀ x : C,∃ I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion),
        x.val.val∈I.U ∧ ∀ᶠ y in 𝓝 x.val,
        y.val∈I.U ∧ (y∈C↔I.clock y.val=0) ∧
        (y∈P↔I.clock y.val<0) ∧ (y∈F↔0<I.clock y.val) := by
  intro C
  classical
  let _ : LocallyPathConnectedSpace H.outside := actualOutside_locallyPathConnected H
  let _ : SimplyConnectedSpace H.outside := H.actualOutside_simplyConnected
  let _ : PreconnectedSpace C :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  choose I U Uo UI UM Z using H.actualS1_distinguished_cut_has_cooriented_physical_room a
  let d := fun i : C=>fun x : H.outside=>(I i).clock x.val
  have Dc : ∀ i, ContinuousOn (d i) (U i) := fun i=>
    (I i).continuousOn_clock.comp continuous_subtype_val.continuousOn (UM i)
  have Side (i j : C) (x : H.outside) (X : x∈U i∩U j)
      (XS : x∈C) : ∀ᶠ y in 𝓝 x,(0<d i y↔0<d j y) := by
    have A' : x.val∈range H.cut.inclusion := connectedComponentIn_subset H.cutInExterior a XS
    have L : ∀ᶠ y in 𝓝 x.val,(0<(I i).clock y↔0<(I j).clock y) :=
      (I i).agrees_on_future_side (I j) x.val (UM i x X.1) (UM j x X.2) A'
    have T : Tendsto (Subtype.val : H.outside→M) (𝓝 x) (𝓝 x.val) :=
      continuous_subtype_val.continuousAt.tendsto
    exact T.eventually L
  obtain ⟨K,E⟩ := actualS1_actual_canonical_cover_reads_native_rooms C
    (H.cutComponent_closed a A) U Uo UI d Dc Z Side
  obtain ⟨P,F,Po,Fo,PF,PC,FC,all,L⟩ := K.original_cut_has_two_actual_open_sides
    (H.cutComponent_closed a A) ⟨a,mem_connectedComponentIn A⟩
  refine ⟨P,F,Po,Fo,PF,PC,FC,all,?_⟩
  intro x
  have hx : x.val∈K.U x.val := by rw [(E x).1]; exact UI x
  have Lx := L x.val x.val hx x.property
  rw [(E x).2] at Lx
  refine ⟨I x,UM x _ (UI x),?_⟩
  filter_upwards [(Uo x).eventually_mem (UI x),Lx] with y Y T
  exact ⟨UM x y Y,Z x y Y,T⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_old_cut_global_sides_keep_same_future_clocks