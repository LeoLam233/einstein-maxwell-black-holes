import DOC_ACTUAL_OPEN_TAIL_TUBE_R2
import TOD4_TOD5_S1_ACTUAL_THE_ARTIFICIAL_TRANSVERSE_RIM_OFF_THE_ORIGINAL_TAIL_MISSES_THE_SAME_LABELLED_OLD_CUT_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S Y : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
set_option maxHeartbeats 2350000 in
/-- The original selected AF cut itself is not ambient open. Its native
stationary tube gives an ambient open collar at *every* farther radius,
using the same cofinal end and its true flow. -/
theorem ClassificationInput.actualS1_same_selected_end_has_its_genuine_open_stationary_collar_at_every_farther_radius
    (H : ClassificationInput (M:=M) (S:=S)) (r : ℝ) (hr : H.R<r) :
    IsOpen (saturation H.flow (endTail H.selectedEnd.ι r)) := by
  obtain ⟨e,R⟩ := H.actualOpenTailTube_product
  let A : Set (ℝ×H.FarLabel) := {a | r<‖a.2.val‖}
  have Ao : IsOpen A :=
    isOpen_lt continuous_const
      ((continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : ℝ×H.FarLabel→H.FarLabel))).norm)
  let B : Set H.actualOpenTailTube := e '' A
  have Bo : IsOpen B := e.isOpenMap _ Ao
  let C : Set H.outside := (Subtype.val : H.actualOpenTailTube→H.outside) '' B
  have Co : IsOpen C := H.actualOpenTailTube_isOpen.isOpenMap_subtype_val _ Bo
  let E : Set M := (Subtype.val : H.outside→M) '' C
  have EO : IsOpen E := H.actualOutside_isOpen.isOpenMap_subtype_val _ Co
  have eq : E=saturation H.flow (endTail H.selectedEnd.ι r) := by
    ext x
    constructor
    · rintro ⟨_,⟨_,⟨a,A,rfl⟩,rfl⟩,rfl⟩
      exact ⟨a.1,H.selectedEnd.ι a.2.val,⟨a.2.val,A,rfl⟩,(R a).symm⟩
    · rintro ⟨t,_,⟨y,Y,rfl⟩,hy⟩
      let a : ℝ×H.FarLabel := (t,⟨y,hr.trans Y⟩)
      exact ⟨(e a).val,⟨e a,⟨a,Y,rfl⟩,rfl⟩,(R a).trans hy⟩
  exact eq ▸ EO

set_option maxHeartbeats 2700000 in
/-- Delete a genuine open preserved far collar from the transverse
frontier. The residual rim is compact and automatically misses the
same labelled old cut, so it already pays the artificial sign buffers. -/
theorem ClassificationInput.actualS1_the_true_far_collar_leaves_a_compact_artificial_rim_with_its_two_original_sign_buffers
    (H : ClassificationInput (M:=M) (S:=S)) (hCore : H.OriginalMarkedCofinalCore) (x : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x.val) :
    let L := ActualS1OriginalLabel H
    ∃ r₀>H.R,∀ r≥r₀,∀ s>H.R,s<r →
      let K := H.actualS1SelectedTruncatedOldClosure x r
      let T := saturation H.flow (endTail H.selectedEnd.ι s)
      ∀ (p : L→Y) (A : Set Y) (G : Set L),IsCompact G→ContinuousOn p G→
        MapsTo p K (interior A) →
        let R := G∩p ⁻¹' frontier A∩(OriginalExteriorSideGerm.point ⁻¹' T)ᶜ
        IsOpen T ∧ IsCompact R ∧
        R⊆(closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val)))ᶜ ∧
        ∃ (UP UF AP AF : Set L),
          let P := actualS1OriginalLabelledOldSideBand H x.val S₀.past
          let F := actualS1OriginalLabelledOldSideBand H x.val S₀.future
          IsOpen UP ∧ IsOpen UF ∧ IsCompact AP ∧ IsCompact AF ∧ Disjoint AP AF ∧
          R∩P⊆UP ∧ R∩F⊆UF ∧ G∩UP⊆AP ∧ G∩UF⊆AF ∧ AP⊆G∩P ∧ AF⊆G∩F := by
  intro L
  obtain ⟨r₀,r₀H,front⟩ :=
    H.actualS1_actual_transverse_rim_off_the_same_closed_far_tail_misses_the_original_labelled_cut_closure
      (Y:=Y) hCore x
  refine ⟨r₀,r₀H,?_⟩
  intro r rr s sH sr K T p A G Gc pC KA R
  have To : IsOpen T := H.actualS1_same_selected_end_has_its_genuine_open_stationary_collar_at_every_farther_radius s sH
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp Gc
  let E : Set G := {z | p z.val∈frontier A∧z.val.point∉T}
  have EC : IsClosed E :=
    (isClosed_frontier.preimage (continuousOn_iff_continuous_domRestrict.mp pC)).inter
      (To.isClosed_compl.preimage (OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val))
  have eq : (Subtype.val : G→L) '' E = R := by
    ext z
    constructor
    · rintro ⟨y,Y,rfl⟩
      exact ⟨⟨y.property,Y.1⟩,Y.2⟩
    · intro Z
      exact ⟨⟨z,Z.1.1⟩,⟨Z.1.2,Z.2⟩,rfl⟩
  have Rc : IsCompact R := eq ▸ EC.isCompact.image continuous_subtype_val
  have outside : R⊆(OriginalExteriorSideGerm.point ⁻¹' (H.selectedEnd.ι '' {y : SpaceModel | r≤‖y‖}))ᶜ := by
    rintro z Rz ⟨y,Y,E⟩
    have I : H.selectedEnd.ι y∈endTail H.selectedEnd.ι s :=
      ⟨y,sr.trans_le Y,rfl⟩
    apply Rz.2
    exact ⟨0,H.selectedEnd.ι y,I,(H.flow.zero _).trans E⟩
  have miss := front r rr p A R KA (fun _ Z=>Z.1.2) outside
  obtain ⟨UP,UF,AP,AF,UPo,UFo,APc,AFc,D,RP,RF,GP,GF,P,F,_,_⟩ :=
    H.actualS1_same_artificial_rim_has_two_compact_distinct_original_sign_bands
      x.val S₀ G R Gc Rc (fun _ Z=>Z.1.1) miss
  exact ⟨To,Rc,miss,UP,UF,AP,AF,UPo,UFo,APc,AFc,D,RP,RF,GP,GF,P,F⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_selected_end_has_its_genuine_open_stationary_collar_at_every_farther_radius
#print axioms EMClassification.ClassificationInput.actualS1_the_true_far_collar_leaves_a_compact_artificial_rim_with_its_two_original_sign_buffers
