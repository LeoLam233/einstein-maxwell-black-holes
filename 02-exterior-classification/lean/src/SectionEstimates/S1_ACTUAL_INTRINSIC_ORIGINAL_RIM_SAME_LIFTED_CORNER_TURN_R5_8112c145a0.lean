import TOD4_TOD5_S1_ACTUAL_SAME_NORMALIZED_VERTICAL_APPROACHES_ITS_TWO_ORDINARY_RIM_LABELS_R4
import TOD4_TOD5_S1_ACTUAL_TRUE_SELECTED_CORNER_WEAK_ROOM_KEEPS_OWN_CLOSED_LABEL_AND_OLD_SIDES
import TOD4_TOD5_S1_ACTUAL_LIFTED_ROUGH_ARC_STAYS_IN_OWN_SELECTED_CLOSED_BRANCH_R3
import TOD4_TOD5_S1_ACTUAL_SAME_PHYSICAL_CUT_AND_FACES_EXCLUDE_TRUE_CORNER_TURN_R8

open Set Filter Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 3400000 in
/-- For a real continuous lift of the physical rough path, old
rim contacts defined intrinsically in its retained labels
exclude a turn. All exact graph heights in the proof are read
in the one normalized box selected by the label at the turn. -/
theorem ClassificationInput.actualS1_intrinsic_rim_contacts_exclude_same_true_lifted_turn
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (S0 : ActualS1RetainedOriginalSides H a)
    {Γ : Set M} {b : ℝ→M} {l t : ℝ} (A : ActualS1SameOriginalRoughCausalArc H Γ b l)
    (T : t∈Ioo (0:ℝ) l)
    (lifted : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (liftC : ContinuousAt lifted t) (P : ∀ s,(lifted s).point=b s)
    (p : b t∈H.HplusClosed) (m : b t∈H.HminusClosed)
    (B : ∀ᶠ s in 𝓝[>] t,b s∈H.HplusClosed ∧ b s∉H.HminusClosed ∧
      b s∈chronoFuture H.g H.timeDirection H.saturatedEnd ∧
      ActualS1LabelIntrinsicRimContact H a S0.past (lifted s))
    (C : ∀ᶠ s in 𝓝[<] t,b s∈H.HminusClosed ∧ b s∉H.HplusClosed ∧
      b s∈chronoPast H.g H.timeDirection H.saturatedEnd ∧
      ActualS1LabelIntrinsicRimContact H a S0.future (lifted s)) : False := by
  obtain ⟨D,F,side,_,_,sideD,_,same,stay⟩ :=
    H.actualS1_lifted_original_arc_keeps_one_actual_selected_closed_branch_at_turn b lifted t liftC P p m
  obtain ⟨J,read,Sides⟩ :=
    D.actualS1_same_true_selected_corner_builds_one_weak_graph_reading_its_closed_faces_and_old_sides
      side sideD same F a S0
  let e := extChartAt STModel (b t)
  let z := e (b t)
  let w := fun q=>J.A.symm (e q-z)
  have eC : ContinuousAt e (b t) := (continuousOn_extChartAt (b t)).continuousAt
    ((isOpen_extChartAt_source (b t)).mem_nhds (mem_extChartAt_source (b t)))
  have wC : ContinuousAt w (b t) :=
    J.A.symm.continuous.continuousAt.comp (eC.sub continuousAt_const)
  have w0 : w (b t)=0 := by simp [w,z]
  have wT : Tendsto (w∘b) (𝓝 t) (𝓝 (0:ℝ×SpaceModel)) := by
    have E := wC.tendsto.comp A.2.1.continuousAt.tendsto
    rw [w0] at E
    exact E
  have zT : Tendsto (fun s=>(w (b s)).2) (𝓝 t) (𝓝 (0:SpaceModel)) :=
    (continuous_snd.continuousAt (x:=(0:ℝ×SpaceModel))).tendsto.comp wT
  have oldChart : ∀ᶠ s in 𝓝 t,b s∈e.source := A.2.1.continuousAt.tendsto.eventually
    ((isOpen_extChartAt_source (b t)).eventually_mem (mem_extChartAt_source (b t)))
  have inv (q : M) (I : q∈e.source) : e.symm (z+J.A ((w q).1,(w q).2))=q := by
    have Eq : z+J.A ((w q).1,(w q).2)=e q := by
      have P : ((w q).1,(w q).2)=w q := by cases w q; rfl
      rw [P]
      change z+J.A (J.A.symm (e q-z))=e q
      rw [J.A.apply_symm_apply]
      abel
    rw [Eq,e.left_inv I]
  have newCut : ∀ᶠ x in 𝓝 (0:SpaceModel),J.lo x<J.hi x→J.lo x≤J.f x ∧ J.f x≤J.hi x ∧
      (J.lo x<J.f x→J.f x<J.hi x→e.symm (z+J.A (J.f x,x))∈range H.cut.inclusion) := by
    filter_upwards [J.cut] with x X G
    obtain ⟨L,U,R⟩ := X G
    refine ⟨L,U,fun l h=>?_⟩
    obtain ⟨c,E,Rc⟩ := R (J.f x) ⟨l,h⟩
    have X : c∈H.cutInExterior := connectedComponentIn_subset _ _ (Rc.mpr rfl)
    change c.val∈range H.cut.inclusion at X
    rw [←E]
    exact X
  have loc := (((A.2.1.continuousAt.tendsto.eventually read).and stay).and oldChart).and
    (zT.eventually ((J.room.and J.cut).and Sides))
  have post : ∀ᶠ s in 𝓝[>] t,J.f (w (b s)).2=(w (b s)).1 ∧ J.hi (w (b s)).2=(w (b s)).1 := by
    filter_upwards [loc.filter_mono nhdsWithin_le_nhds,B] with s M B
    obtain ⟨⟨⟨F,Stay⟩,Src⟩,⟨⟨Rooms,Cut⟩,Sides⟩⟩ := M
    obtain ⟨_,_,Hi,_,gap⟩ := F Stay
    obtain ⟨hp,hn,Vis,contact⟩ := B
    have gap' := gap (Or.inl ⟨hp,hn⟩)
    have eH := Hi.mp hp
    have point : (lifted s).point=e.symm (z+J.A (J.hi (w (b s)).2,(w (b s)).2)) := by
      rw [P s,←eH,inv _ Src]
    have vt := (J.actualS1_same_vertical_tends_to_both_original_ordinary_rim_labels
      _ gap' (Rooms gap') (lifted s) (lifted s)).1 point (by rwa [P s])
    have Z := (J.actualS1_same_normalized_weak_graph_reads_both_intrinsic_original_label_contacts
      S0 _ gap' (Rooms gap') ⟨(Cut gap').1,(Cut gap').2.1⟩ (Sides gap') (lifted s) (lifted s)).1
        point vt contact
    exact ⟨Z.trans eH.symm,eH.symm⟩
  have pre : ∀ᶠ s in 𝓝[<] t,J.f (w (b s)).2=(w (b s)).1 ∧ J.lo (w (b s)).2=(w (b s)).1 := by
    filter_upwards [loc.filter_mono nhdsWithin_le_nhds,C] with s M C
    obtain ⟨⟨⟨F,Stay⟩,Src⟩,⟨⟨Rooms,Cut⟩,Sides⟩⟩ := M
    obtain ⟨_,_,_,Lo,gap⟩ := F Stay
    obtain ⟨hp,hn,Vis,contact⟩ := C
    have gap' := gap (Or.inr ⟨hp,hn⟩)
    have eL := Lo.mp hp
    have point : (lifted s).point=e.symm (z+J.A (J.lo (w (b s)).2,(w (b s)).2)) := by
      rw [P s,←eL,inv _ Src]
    have vt := (J.actualS1_same_vertical_tends_to_both_original_ordinary_rim_labels
      _ gap' (Rooms gap') (lifted s) (lifted s)).2 point (by rwa [P s])
    have Z := (J.actualS1_same_normalized_weak_graph_reads_both_intrinsic_original_label_contacts
      S0 _ gap' (Rooms gap') ⟨(Cut gap').1,(Cut gap').2.1⟩ (Sides gap') (lifted s) (lifted s)).2
        point vt contact
    exact ⟨Z.trans eL.symm,eL.symm⟩
  exact H.actualS1_same_visible_graph_actual_old_cut_and_face_readings_exclude_original_turn
    A T J.A J.normal J.future J.lo J.hi J.f J.l0 J.h0 J.f0 J.fc J.lc J.hc J.froom
    J.v J.u J.hv J.hu J.uv J.lD J.hD J.U J.Uo J.read J.chart J.line J.V J.room newCut post pre

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_intrinsic_rim_contacts_exclude_same_true_lifted_turn
