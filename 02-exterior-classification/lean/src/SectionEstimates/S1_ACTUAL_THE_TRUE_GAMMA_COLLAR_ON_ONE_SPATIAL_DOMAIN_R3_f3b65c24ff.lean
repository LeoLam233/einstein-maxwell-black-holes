import TOD4_TOD5_S1_ACTUAL_EVERY_REAL_COLLARED_GAMMA_CONTACT_SELECTS_ITS_OWN_NATIVE_PRESMOOTHING_OPEN_REFINEMENT_R11
import TOD4_TOD5_S1_ACTUAL_AN_ACTIVE_TRUE_DONOR_USES_ONLY_THE_LABELLED_CLOSED_VISIBLE_PART_OF_ITS_COMPACT_NATIVE_TARGET

namespace EMClassification
open Set Filter Function Topology Metric MeasureTheory Tod4
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
  {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
  {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}

namespace ActualS1RawCatalogueWithOriginalOpenLabelBuffer

abbrev s1q (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :=
  Quotient (actualS1ShortLocalFlowSetoid B.catalogue.data.core.U B.catalogue.data.core.φ
    B.catalogue.data.core.r B.catalogue.data.core.T)

abbrev s1physical (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    B.catalogue.data.core.Q→M :=
  B.catalogue.data.core.π∘Subtype.val

abbrev s1E (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    Set B.catalogue.data.core.Q :=
  Subtype.val ⁻¹' B.catalogue.data.core.D₀

abbrev s1D (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) : Set B.s1q :=
  Quotient.mk (actualS1ShortLocalFlowSetoid B.catalogue.data.core.U B.catalogue.data.core.φ
    B.catalogue.data.core.r B.catalogue.data.core.T) '' (Subtype.val ⁻¹' B.s1E)

abbrev s1Y (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) : Set B.s1q :=
  B.catalogue.data.core.W∩closure B.s1D

abbrev s1Past (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    Set B.catalogue.data.core.Q :=
  B.s1physical ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)

abbrev s1Fut (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    Set B.catalogue.data.core.Q :=
  B.s1physical ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)

abbrev s1old (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) (q : B.s1Y) : ℝ :=
  B.catalogue.data.τ (B.catalogue.data.core.Γ q).val

abbrev s1clock (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C)
    (c : B.catalogue.data.core.Q→ℝ) (q : B.s1Y) : ℝ :=
  c (B.catalogue.data.core.Γ q).val

abbrev S1WeakWriter (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :=
  ActualS1ShortClosedWeakRoom B.catalogue.data.core.U B.catalogue.data.core.φ B.catalogue.data.core.r
    B.catalogue.data.core.T B.catalogue.data.τ id B.s1D B.s1Past B.s1Fut B.s1E

abbrev S1PhysicalWriter (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C)
    (e : OpenPartialHomeomorph B.s1q SpaceModel) (W : B.S1WeakWriter) :=
  ActualS1WrittenPhysicalWeakRoom H B.s1physical B.catalogue.data.core.V B.catalogue.data.core.U
    B.catalogue.data.core.φ B.catalogue.data.core.r B.catalogue.data.core.T B.catalogue.data.τ
    B.s1E B.s1Past B.s1Fut B.s1D e W

/-- An original closed smoothing room, with its full physical writer,
actually closed receiving target and open positive donor stencil. The
same old and second clocks are read on the entire original transverse
price domain, not just on the chosen center. -/
structure S1GammaSmoothingCell (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C)
    (τ₂ : B.catalogue.data.core.Q→ℝ) (q : B.s1Y)
    (V : Set B.s1q) (e : OpenPartialHomeomorph B.s1q SpaceModel) where
  W : B.S1WeakWriter
  R : B.S1PhysicalWriter e W
  O : Set B.s1q
  Oo : IsOpen O
  qO : q.val∈O
  OW : O⊆W.O
  OE : O⊆e.source
  OV : O⊆V
  w : ActualS1NativeProductModel→ℝ
  b : ℝ
  a : ℝ
  bpos : 0<b
  apos : 0<a
  ballIn : ball (e q.val) b⊆R.Z
  dir : SpaceModel
  s : ℝ
  c : ℝ
  ε : ℝ
  cpos : 0<c
  cs : c<s
  sb : s<b
  eps : 0<ε
  fitted : MapsTo e O (ball (e q.val) c)
  inverse : ∀ z∈W.J×ˢR.Z,ContDiffAt ℝ ∞ R.F.symm (R.F z)
  readOn : ∀ y : B.s1Y,y.val∈O→B.catalogue.data.core.Γ y=W.γ y.val
  matrixRoom : closedBall ((W.h∘e.symm) (e q.val),e q.val) a ⊆ W.J×ˢR.Z
  clockSmooth : ∀ v∈closedBall ((W.h∘e.symm) (e q.val),e q.val) a,ContDiffAt ℝ ∞ w v
  samples :
    let A := R.Z∩{y|R.lo y≤R.hi y}
    let P := R.Z∩{y|R.lo y<R.hi y}
    let Y := ball (e q.val) b∩A
    let Y' := ball (e q.val) b∩P
    let L := closedBall (e q.val) c∩A
    let L' := ball (e q.val) s∩P
    let u := W.h∘e.symm
    let g := actualS1NativeProductMetric (coordTensor H.g R.m) R.F
    let K := closedBall (u (e q.val),e q.val) a
    Nonempty (ActualS1NativePreSmoothingRoom u w g Y Y' K) ∧
    (∀ z∈Y,∃ y : B.s1Y,
      y.val=e.symm z∧y.val∈V∧B.catalogue.data.core.Γ y=W.γ y.val∧
        u z=B.s1old y∧w (u z,z)=B.s1clock τ₂ y)∧
    IsOpen L'∧IsCompact L∧L⊆closure L'∧closure L'⊆Y∧L'⊆Y'∧
    ∀ δ∈Ioo (0:ℝ) ε,∀ z∈L,∀ h : SpaceModel,‖h‖≤δ→z+δ•dir-h∈L'

namespace S1GammaSmoothingCell

variable {B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C}
  {τ₂ : B.catalogue.data.core.Q→ℝ} {q : B.s1Y}
  {V : Set B.s1q} {e : OpenPartialHomeomorph B.s1q SpaceModel}

abbrev closedView (A : S1GammaSmoothingCell B τ₂ q V e) : Set SpaceModel :=
  A.R.Z∩{z|A.R.lo z≤A.R.hi z}

abbrev openView (A : S1GammaSmoothingCell B τ₂ q V e) : Set SpaceModel :=
  A.R.Z∩{z|A.R.lo z<A.R.hi z}

abbrev Y (A : S1GammaSmoothingCell B τ₂ q V e) : Set SpaceModel :=
  ball (e q.val) A.b∩A.closedView

abbrev Yplus (A : S1GammaSmoothingCell B τ₂ q V e) : Set SpaceModel :=
  ball (e q.val) A.b∩A.openView

abbrev target (A : S1GammaSmoothingCell B τ₂ q V e) : Set SpaceModel :=
  closedBall (e q.val) A.c∩A.closedView

abbrev sample (A : S1GammaSmoothingCell B τ₂ q V e) : Set SpaceModel :=
  ball (e q.val) A.s∩A.openView

abbrev u (A : S1GammaSmoothingCell B τ₂ q V e) : SpaceModel→ℝ :=
  A.W.h∘e.symm

abbrev g (A : S1GammaSmoothingCell B τ₂ q V e) :
    ActualS1NativeProductModel→ActualS1NativeProductMetric :=
  actualS1NativeProductMetric (coordTensor H.g A.R.m) A.R.F

abbrev K (A : S1GammaSmoothingCell B τ₂ q V e) : Set ActualS1NativeProductModel :=
  closedBall (A.u (e q.val),e q.val) A.a

theorem target_in_writer (A : S1GammaSmoothingCell B τ₂ q V e) :
    A.target⊆e.target := fun _ Z=>A.R.ZE Z.2.1

theorem target_in_domain (A : S1GammaSmoothingCell B τ₂ q V e) :
    A.target⊆A.Y := A.samples.2.2.2.2.1.trans A.samples.2.2.2.2.2.1

theorem read_active_visible_target (A : S1GammaSmoothingCell B τ₂ q V e) :
    A.O∩closure B.s1D⊆e.symm '' A.target ∧
      e.symm '' A.target⊆A.W.O ∧
      ∀ y∈A.O∩closure B.s1D,e y∈A.target := by
  obtain ⟨a,_,b⟩ := Tod4.ActualS1WrittenPhysicalWeakRoom.actual_support_points_in_the_true_closed_base_are_read_in_the_same_compact_native_target
    H B.s1physical B.catalogue.data.core.V B.catalogue.data.core.U B.catalogue.data.core.φ
    B.catalogue.data.core.r B.catalogue.data.core.T B.catalogue.data.τ B.s1E B.s1Past B.s1Fut
    B.s1D e A.W A.R A.O A.OW (e q.val) A.c A.fitted
  refine ⟨a,?_,?_⟩
  · rintro _ ⟨z,Z,rfl⟩
    rw [A.R.Oread]
    exact ⟨z,Z.2.1,rfl⟩
  · intro y Y
    obtain ⟨z,Z,h⟩ := a Y
    rw [←h,e.right_inv (b Z)]
    exact Z

end S1GammaSmoothingCell

set_option maxHeartbeats 19000000 in
theorem actual_one_genuine_selected_clock_pays_a_registered_smoothing_cell_in_every_requested_open_original_collar
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let G := B.catalogue.data.core
    let I : Set G.Q := Subtype.val ⁻¹' (G.f '' (Subtype.val ⁻¹' C))
    ∀ (e : I→OpenPartialHomeomorph B.s1q SpaceModel),
    (∀ q : B.s1Y,∃ (i : I) (W : B.S1WeakWriter) (O : Set B.s1q),
      IsOpen O∧q.val∈O∧O⊆W.O∧W.O⊆(e i).source∧
      (∃ R : B.S1PhysicalWriter (e i) W,∀ z∈W.J×ˢR.Z,ContDiffAt ℝ ∞ R.F.symm (R.F z))∧
      ∀ y : B.s1Y,y.val∈O→G.Γ y=W.γ y.val) →
    ∀ {ι : Type*} (J : Finset ι) (A : ι→OpenPartialHomeomorph G.Q M) (m : ι→M)
      (U : ι→Set G.Q) (τ₂ : G.Q→ℝ),
    (∀ j∈J,IsOpen (U j)∧U j⊆(A j).source∧
      MapsTo B.s1physical (closure (U j)) (extChartAt STModel (m j)).source∧
      EqOn B.s1physical (A j) (A j).source) →
    (∀ j∈J,ContMDiffOn STModel RModel ∞ (τ₂∘(A j).symm) ((A j) '' U j)) →
    (∀ j∈J,∀ y∈U j,∀ v : SpaceTimeModel,
      let ep := extChartAt STModel (m j)
      let z := ep (G.π y.val)
      let g := H.actualS1AuxiliaryWrittenMetric G.V (m j)
      let g₁ := coordTensor H.g (m j)
      chartB g z v v=1→chartB g₁ z v v≤0→
        chartB g₁ z v (writtenTime G.V (m j) z)≤0→
        (1/2:ℝ)≤fderiv ℝ (τ₂∘(A j).symm∘ep.symm) z v) →
    ∀ (V : Set B.s1q),IsOpen V→V⊆interior G.W→
    ∀ q : B.s1Y,q.val∈V→(G.Γ q).val∈B.buffer→(G.Γ q).val∈⋃ j∈J,U j→
      ∃ i : I,Nonempty (S1GammaSmoothingCell B τ₂ q V (e i)) := by
  intro G I e atlas ι J A m U τ₂ charts smooth price V Vo VG q qV qB qC
  obtain ⟨i,W,R,O,j,b,a,d,s,c,ε,jJ,OO,qO,OW,OE,OV,fit,bIn,bp,ap,inv,same,read,mat,csmooth,_,pr,
    cp,cs,sb,ep,SO,LC,T1,T2,T3,samples⟩ :=
    B.actual_every_native_gamma_contact_shrinks_inside_its_own_original_open_collar_and_keeps_both_clocks_on_all_true_samples
      e atlas J A m U τ₂ charts smooth price V Vo VG q qV qB qC
  let w := (((τ₂∘(A j).symm)∘(extChartAt STModel (m j)).symm)∘H.rechart R.m (m j))∘R.F
  exact ⟨i,⟨⟨W,R,O,OO,qO,OW,OE,OV,w,b,a,bp,ap,bIn,d,s,c,ε,cp,cs,sb,ep,fit,inv,same,
    mat,csmooth,⟨pr,read,SO,LC,T1,T2,T3,samples⟩⟩⟩⟩

end ActualS1RawCatalogueWithOriginalOpenLabelBuffer
end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.S1GammaSmoothingCell.target_in_writer
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.S1GammaSmoothingCell.target_in_domain
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.S1GammaSmoothingCell.read_active_visible_target
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_one_genuine_selected_clock_pays_a_registered_smoothing_cell_in_every_requested_open_original_collar
