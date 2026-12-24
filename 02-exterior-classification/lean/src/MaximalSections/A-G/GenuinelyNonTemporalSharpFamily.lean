import C30RTod5SameDoubleNativeLorentzR2
import C30RTod5OneNativeSharpFamily

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix
open Tod3.StationaryTransform Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section

variable {B I J : Type*} [TopologicalSpace B] {d : B→ℝ}

/-- The raw sharp family need not keep the original clock temporal in
the core. Only the untransformed s=1 tensor defines the fixed reference
volume. In the preserved true core a temporal comparison clock will
instead be paid by a previously constructed maximal graph. -/
structure ActualSignedGenuineSharpPhysicalPieces
    (C : ActualPhysicalDoubleChartCover d I SpaceModel) (S : Set ℝ) where
  region : J→Set (ActualFillingDouble d)
  region_open : ∀ j,IsOpen (region j)
  cover : ∀ p,∃ j,p∈region j
  tensor : J→ℝ→I→SpaceModel→Matrix Ix4 Ix4 ℝ
  smooth : ∀ j i a b,ContDiffOn ℝ ∞
    (fun z : ℝ×SpaceModel=>tensor j z.1 i z.2 a b)
      (S×ˢ((C.chart i).target∩(C.chart i).symm ⁻¹' region j))
  frame : ∀ j s i y,s∈S→y∈(C.chart i).target→(C.chart i).symm y∈region j→
    (tensor j s i y).det<0 ∧ (tensor j s i y).transpose=tensor j s i y ∧
    ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ u v,actualFillingPair4 (tensor j s i y) u v=graphMinkowskiPair (L u) (L v)
  original_temporal : ∀ j i y,y∈(C.chart i).target→(C.chart i).symm y∈region j→
    ((tensor j 1 i y)⁻¹) 0 0<0
  actual_overlap : ∀ j k s i i' x,s∈S→x∈region j→x∈region k→
    x∈(C.chart i).source∩(C.chart i').source→
    let D := actualSpatialJacobian (fun y=>C.chart i' ((C.chart i).symm y)) (C.chart i x)
    let P := actualFillingStationaryBlock D
    tensor j s i (C.chart i x)=P.transpose*tensor k s i' (C.chart i' x)*P
  exact_same_side : ∀ j k s i y,s∈S→y∈(C.chart i).target→
    (C.chart i).symm y∈region j→(C.chart i).symm y∈region k→
    tensor j s i y=tensor k s i y

namespace ActualSignedGenuineSharpPhysicalPieces
variable {C : ActualPhysicalDoubleChartCover d I SpaceModel} {S : Set ℝ}

def actualTensor (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)
    (s : ℝ) (i : I) (y : SpaceModel) : Matrix Ix4 Ix4 ℝ :=
  W.tensor (Classical.choose (W.cover ((C.chart i).symm y))) s i y

theorem reads_actual_open_piece (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)
    (j : J) {s : ℝ} {i : I} {y : SpaceModel}
    (hs : s∈S) (Y : y∈(C.chart i).target) (P : (C.chart i).symm y∈W.region j) :
    W.actualTensor s i y=W.tensor j s i y :=
  W.exact_same_side _ j s i y hs Y (Classical.choose_spec (W.cover ((C.chart i).symm y))) P

theorem physical_sign_and_frame (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)
    {s : ℝ} {i : I} {y : SpaceModel} (hs : s∈S) (Y : y∈(C.chart i).target) :
    (W.actualTensor s i y).det<0 ∧ (W.actualTensor s i y).transpose=W.actualTensor s i y ∧
    ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ u v,actualFillingPair4 (W.actualTensor s i y) u v=graphMinkowskiPair (L u) (L v) :=
  W.frame _ s i y hs Y (Classical.choose_spec (W.cover ((C.chart i).symm y)))

theorem glued_joint (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)
    (SO : IsOpen S) (i : I) (a b : Ix4) :
    ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>W.actualTensor z.1 i z.2 a b)
      (S×ˢ(C.chart i).target) := by
  intro z Z
  obtain ⟨j,P⟩ := W.cover ((C.chart i).symm z.2)
  have Sd : IsOpen ((C.chart i).target∩(C.chart i).symm ⁻¹' W.region j) :=
    (C.chart i).continuousOn_symm.isOpen_inter_preimage (C.chart i).open_target (W.region_open j)
  have atZ : z∈S×ˢ((C.chart i).target∩(C.chart i).symm ⁻¹' W.region j) := ⟨Z.1,Z.2,P⟩
  have Q := (SO.prod Sd).mem_nhds atZ
  apply ContDiffAt.contDiffWithinAt
  apply ((W.smooth j i a b).contDiffAt Q).congr_of_eventuallyEq
  filter_upwards [Q] with q H
  exact congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M a b) (W.reads_actual_open_piece j H.1 H.2.1 H.2.2)

theorem glued_covariance (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)
    {s : ℝ} (hs : s∈S) (i i' : I) (x : ActualFillingDouble d)
    (X : x∈(C.chart i).source∩(C.chart i').source) :
    let D := actualSpatialJacobian (fun y=>C.chart i' ((C.chart i).symm y)) (C.chart i x)
    let P := actualFillingStationaryBlock D
    W.actualTensor s i (C.chart i x)=P.transpose*W.actualTensor s i' (C.chart i' x)*P := by
  dsimp only
  obtain ⟨j,H⟩ := W.cover x
  rw [W.reads_actual_open_piece j hs ((C.chart i).map_source X.1) (by rwa [(C.chart i).left_inv X.1]),
      W.reads_actual_open_piece j hs ((C.chart i').map_source X.2) (by rwa [(C.chart i').left_inv X.2])]
  exact W.actual_overlap j j s i i' x hs H H X

def originalReferenceBook (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)
    (SO : IsOpen S) (one : (1:ℝ)∈S) : ActualFillingIndexedNativeLorentzBook C where
  metric := W.actualTensor 1
  smooth i a b :=
    (W.glued_joint SO i a b).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ Y=>⟨one,Y⟩)
  negative i y Y := (W.physical_sign_and_frame one (i:=i) Y).1
  symmetric i y Y := (W.physical_sign_and_frame one (i:=i) Y).2.1
  temporal i y Y := W.original_temporal _ i y Y (Classical.choose_spec (W.cover ((C.chart i).symm y)))
  covariance i j x X := W.glued_covariance one i j x X

end ActualSignedGenuineSharpPhysicalPieces

set_option maxHeartbeats 0 in
/-- The one physical sharp family belongs to the SAME exact stationary
product and original native volume at all parameters. Four tensor
columns and genuine chart normalization are kept, but no global
negative inverse time-time slot is imposed on transformed metrics.
Where a model collar does keep this slot, it is read off literally. -/
theorem ActualSignedGenuineSharpPhysicalPieces.genuineSharpUsesOnlyOriginalTemporalReference
    {C : ActualPhysicalDoubleChartCover d I SpaceModel} {S : Set ℝ}
    (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)
    (SO : IsOpen S) (one : (1:ℝ)∈S) :
    let A := (W.originalReferenceBook SO one).asCenteredStationaryCoordinateBook.ownSpatialAtlas
    ∃ F : C30RTod5ActualSameFillingSharpFamily A,
      (∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
        (S×ˢ(A.chart p).target)) ∧
      (∀ s∈S,∀ (p : ActualFillingDouble d) y μ,
        (F.nativeSharp s).metricAt μ p (actualFillingNativeADMRead p y)=W.actualTensor s (C.index d p) y) ∧
      (∀ s∈S,∀ p y,y∈(A.chart p).target→∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (L u) (L v)) ∧
      (∀ s∈S,∀ j p y,y∈(A.chart p).target→(A.chart p).symm y∈W.region j→
        F.G s p y=W.tensor j s (C.index d p) y) := by
  classical
  intro A
  let A₀ := (W.originalReferenceBook SO one).asCenteredStationaryCoordinateBook
  let q (s : ℝ) : S := if T : s∈S then ⟨s,T⟩ else ⟨1,one⟩
  have qr (s : ℝ) (hs : s∈S) : (q s).val=s := by simp only [q,dif_pos hs]
  have cj (p : ActualFillingDouble d) : A.chart p=C.chart (C.index d p) := rfl
  let F : C30RTod5ActualSameFillingSharpFamily A :=
    { G := fun s p=>W.actualTensor (q s) (C.index d p)
      smooth := fun s p i j=>by
        have D : ContDiff ℝ ∞ (fun y : SpaceModel=>((q s).val,y)) := contDiff_const.prodMk contDiff_id
        exact (W.glued_joint SO (C.index d p) i j).comp D.contDiffOn
          (fun y Y=>⟨(q s).property,Y⟩)
      negative := fun s p y Y=>(W.physical_sign_and_frame (q s).property (i:=C.index d p) Y).1
      symmetric := fun s p y Y=>(W.physical_sign_and_frame (q s).property (i:=C.index d p) Y).2.1
      transition := fun p q x X=>(A₀.chart_change p q x X).of_le (by simp)
      sameMetric := fun s p q' x X=>W.glued_covariance (q s).property (C.index d p) (C.index d q') x X }
  have exactS (s : ℝ) (hs : s∈S) (p : ActualFillingDouble d) (y : SpaceModel) :
      F.G s p y=W.actualTensor s (C.index d p) y := by
    change W.actualTensor (q s) (C.index d p) y=_
    rw [qr s hs]
  refine ⟨F,?_,?_,?_,?_⟩
  · intro p a b
    refine (W.glued_joint SO (C.index d p) a b).congr ?_
    intro z Z
    exact congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M a b) (exactS z.1 Z.1 p z.2)
  · intro s hs p y μ
    exact (F.nativeSharpReadsAllOriginalMetricSlots s μ p y).trans (exactS s hs p y)
  · intro s hs p y Y
    rw [exactS s hs]
    exact (W.physical_sign_and_frame hs (i:=C.index d p) Y).2.2
  · intro s hs j p y Y T
    exact (exactS s hs p y).trans (W.reads_actual_open_piece j hs Y T)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualSignedGenuineSharpPhysicalPieces.genuineSharpUsesOnlyOriginalTemporalReference
