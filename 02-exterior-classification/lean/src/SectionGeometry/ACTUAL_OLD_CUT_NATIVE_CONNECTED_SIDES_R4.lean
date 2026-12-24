import TOD4_S1_ACTUAL_CUT_TWO_CONNECTED_NATIVE_HALF_ROOMS_R3
import TOD4_S1_ACTUAL_OLD_CUT_GLOBAL_SIDES_KEEP_PHYSICAL_CLOCK_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Rectangular connected caps are obtained by inverting the actual
cooriented room in the original DOC, not by choosing new signs. -/
theorem ClassificationInput.actualS1_native_original_cut_box_attaches_both_connected_caps
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (P F : Set H.outside) (x : H.cutComponent a)
    (I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion))
    (L : ∀ᶠ y in 𝓝 x.val,y.val∈I.U ∧
      (y∈H.cutComponent a↔I.clock y.val=0) ∧
      (y∈P↔I.clock y.val<0) ∧ (y∈F↔0<I.clock y.val)) :
    x.val∈closure P ∧ x.val∈closure F ∧
      ∃ W : Set H.outside,IsOpen W ∧ x.val∈W ∧
        IsPreconnected (W∩P) ∧ IsPreconnected (W∩F) := by
  classical
  obtain ⟨O,OX,Oo,xO⟩ := mem_nhds_iff.mp L
  let d := extChartAt STModel I.a
  let label : H.outside→ℝ×SpaceModel := fun y=>I.e.symm (d y.val)
  let E := I.e.source∩I.e ⁻¹' d.target
  let q : ℝ×SpaceModel→M := d.symm∘I.e
  have Eo : IsOpen E := I.e.continuousOn.isOpen_inter_preimage
    I.e.open_source (isOpen_extChartAt_target I.a)
  have qC : ContinuousOn q E := (continuousOn_extChartAt_symm I.a).comp
    (I.e.continuousOn.mono inter_subset_left) inter_subset_right
  let E' := E∩q ⁻¹' H.outside
  have Eo' : IsOpen E' := qC.isOpen_inter_preimage Eo H.actualOutside_isOpen
  let read : ℝ×SpaceModel→H.outside := fun p=>
    if s : p∈E' then ⟨q p,s.2⟩ else x.val
  have rC : ContinuousOn read E' := by
    have c : Continuous (fun p : E'=>q p.val) :=
      continuousOn_iff_continuous_domRestrict.mp (qC.mono inter_subset_left)
    have e : (fun p : E'=>read p.val)=(fun p : E'=>(⟨q p.val,p.property.2⟩ : H.outside)) := by
      funext p
      simp only [read,dite_eq_left p.property]
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun p : E'=>read p.val)
    rw [e]
    exact c.subtype_mk _
  let D := E'∩read ⁻¹' O
  have Do : IsOpen D := rC.isOpen_inter_preimage Eo' Oo
  have readVal (y : ℝ×SpaceModel) (Y : y∈E') : (read y).val=q y := by
    simp only [read,dite_eq_left Y]
  have labelMem (y : H.outside) (Y : y∈O) : label y∈E' := by
    have A := (OX Y).1
    have B := I.dom A
    have C := I.tar A
    have J : label y∈I.e.source := I.e.symm.map_source C
    have K : I.e (label y)=d y.val := I.e.right_inv C
    refine ⟨⟨J,?_⟩,?_⟩
    · rw [mem_preimage,K]
      exact d.map_source B
    · change d.symm (I.e (label y))∈H.outside
      rw [K,d.left_inv B]
      exact y.property
  have il (y : H.outside) (Y : y∈O) : read (label y)=y := by
    have C := (OX Y).1
    apply Subtype.ext
    rw [readVal _ (labelMem y Y)]
    change d.symm (I.e (I.e.symm (d y.val)))=y.val
    rw [I.e.right_inv (I.tar C),d.left_inv (I.dom C)]
  have ir (p : ℝ×SpaceModel) (P : p∈D) : label (read p)=p := by
    change I.e.symm (d (read p).val)=p
    rw [readVal _ P.1]
    change I.e.symm (d (d.symm (I.e p)))=p
    rw [d.right_inv P.1.1.2,I.e.left_inv P.1.1.1]
  have lC : ContinuousOn label O := I.e.continuousOn_symm.comp
    ((continuousOn_extChartAt I.a).comp continuous_subtype_val.continuousOn
      (fun y Y=>I.dom ((OX Y).1))) (fun y Y=>I.tar ((OX Y).1))
  let z := (label x.val).2
  have Xz : label x.val=(0,z) := Prod.ext (((OX xO).2.1).mp x.property) rfl
  have Z : ((0:ℝ),z)∈D := Xz ▸ (show label x.val∈D from
    ⟨labelMem x.val xO,by change read (label x.val)∈O; rwa [il x.val xO]⟩)
  exact actualS1_native_clock_produces_both_connected_half_rooms P F O D x.val z
    Oo Do xO Z read label (rC.mono inter_subset_left) lC
    (fun _ p=>p.2) il ir Xz
    (fun y Y=> (OX Y).2.2)

theorem ClassificationInput.actualS1_original_cut_real_past_and_future_are_connected
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (A : a∈H.cutInExterior) :
    let C := H.cutComponent a
    ∃ P F : Set H.outside, IsOpen P ∧ IsOpen F ∧ Disjoint P F ∧ P∪F∪C=univ ∧
      IsConnected P ∧ IsConnected F ∧ C⊆closure P∩closure F := by
  intro C
  let _ : SimplyConnectedSpace H.outside := H.actualOutside_simplyConnected
  obtain ⟨P,F,Po,Fo,PF,_,_,cov,loc⟩ := H.actualS1_old_cut_global_sides_keep_same_future_clocks a A
  have caps (x : C) : x.val∈closure P ∧ x.val∈closure F ∧
      ∃ W : Set H.outside,IsOpen W ∧ x.val∈W ∧
        IsPreconnected (W∩P) ∧ IsPreconnected (W∩F) := by
    obtain ⟨I,_,L⟩ := loc x
    exact H.actualS1_native_original_cut_box_attaches_both_connected_caps a P F x I L
  have CP : C⊆closure P := fun x X=>(caps ⟨x,X⟩).1
  have CF : C⊆closure F := fun x X=>(caps ⟨x,X⟩).2.1
  have hP : P.Nonempty := by
    rcases P.eq_empty_or_nonempty with E|N
    · have J := CP (mem_connectedComponentIn A)
      rw [E,closure_empty] at J
      exact J.elim
    · exact N
  have hF : F.Nonempty := by
    rcases F.eq_empty_or_nonempty with E|N
    · have J := CF (mem_connectedComponentIn A)
      rw [E,closure_empty] at J
      exact J.elim
    · exact N
  have hp := actualS1_one_original_cut_side_preconnected_of_native_half_rooms P F C Po Fo PF
    cov isPreconnected_connectedComponentIn CP (fun y Y=>by
      obtain ⟨W,A,B,E,_⟩ := (caps ⟨y,Y⟩).2.2
      exact ⟨W,A,B,E⟩)
  have hf := actualS1_one_original_cut_side_preconnected_of_native_half_rooms F P C Fo Po PF.symm
    (by rw [union_comm F P]; exact cov) isPreconnected_connectedComponentIn CF (fun y Y=>by
      obtain ⟨W,A,B,_,E⟩ := (caps ⟨y,Y⟩).2.2
      exact ⟨W,A,B,E⟩)
  exact ⟨P,F,Po,Fo,PF,cov,⟨hP,hp⟩,⟨hF,hf⟩,fun _ X=>⟨CP X,CF X⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_native_original_cut_box_attaches_both_connected_caps
#print axioms EMClassification.ClassificationInput.actualS1_original_cut_real_past_and_future_are_connected