import C30RTod5GenuineSameFillingOnClosedParametersR2
import C30RTod5TheLiteralFillingCentersItsOriginalCoreChartsR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.SpinClifford Tod3.StationaryTransform Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {B I J : Type*} [TopologicalSpace B] {d : B→ℝ}

/-- The exact coupled chart choice is retained in the actual
original-reference divergence atlas and in every parameter's
sharp matrix. With the original center chart prescribed on the
unchanged physical copy, construction of the equation cannot switch
to an unrelated overlapping chart. The density is still the one
from the original parameter, including at s=0 limits. -/
theorem ActualSignedGenuineSharpPhysicalPieces.genuineSharpOnTheSamePrescribedNativeCharts
    {C : ActualPhysicalDoubleChartCover d I SpaceModel} {S : Set ℝ}
    (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)
    (one : (1:ℝ)∈S)
    (j : ActualFillingDouble d→I) (hj : ∀ p,p∈(C.chart (j p)).source) :
    let A := ((W.originalReferenceBookWithin one).asPrescribedStationaryCoordinateBook j hj).ownSpatialAtlas
    ∃ F : C30RTod5ActualSameFillingSharpFamily A,
      (∀ p,A.chart p=C.chart (j p)) ∧
      (∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
        (S×ˢ(A.chart p).target)) ∧
      (∀ s∈S,∀ (p : ActualFillingDouble d) y μ,
        (F.nativeSharp s).metricAt μ p (actualFillingNativeADMRead p y)=W.actualTensor s (j p) y) ∧
      (∀ s∈S,∀ p y,y∈(A.chart p).target→∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (L u) (L v)) ∧
      (∀ s∈S,∀ k p y,y∈(A.chart p).target→(A.chart p).symm y∈W.region k→
        F.G s p y=W.tensor k s (j p) y) := by
  classical
  intro A
  let A₀ := (W.originalReferenceBookWithin one).asPrescribedStationaryCoordinateBook j hj
  let q (s : ℝ) : S := if T : s∈S then ⟨s,T⟩ else ⟨1,one⟩
  have qr (s : ℝ) (hs : s∈S) : (q s).val=s := by simp only [q,dif_pos hs]
  have cj (p : ActualFillingDouble d) : A.chart p=C.chart (j p) := rfl
  let F : C30RTod5ActualSameFillingSharpFamily A :=
    { G := fun s p=>W.actualTensor (q s) (j p)
      smooth := fun s p i k=>by
        have D : ContDiff ℝ ∞ (fun y : SpaceModel=>((q s).val,y)) := contDiff_const.prodMk contDiff_id
        exact (W.glued_joint_within (j p) i k).comp D.contDiffOn
          (fun y Y=>⟨(q s).property,Y⟩)
      negative := fun s p y Y=>(W.physical_sign_and_frame (q s).property (i:=j p) Y).1
      symmetric := fun s p y Y=>(W.physical_sign_and_frame (q s).property (i:=j p) Y).2.1
      transition := fun p q x X=>(A₀.chart_change p q x X).of_le (by simp)
      sameMetric := fun s p q' x X=>W.glued_covariance (q s).property (j p) (j q') x X }
  have exactS (s : ℝ) (hs : s∈S) (p : ActualFillingDouble d) (y : SpaceModel) :
      F.G s p y=W.actualTensor s (j p) y := by
    change W.actualTensor (q s) (j p) y=_
    rw [qr s hs]
  refine ⟨F,cj,?_,?_,?_,?_⟩
  · intro p a b
    refine (W.glued_joint_within (j p) a b).congr ?_
    intro z Z
    exact congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M a b) (exactS z.1 Z.1 p z.2)
  · intro s hs p y μ
    exact (F.nativeSharpReadsAllOriginalMetricSlots s μ p y).trans (exactS s hs p y)
  · intro s hs p y Y
    rw [exactS s hs]
    exact (W.physical_sign_and_frame hs (i:=j p) Y).2.2
  · intro s hs k p y Y T
    exact (exactS s hs p y).trans (W.reads_actual_open_piece k hs Y T)

/-- On the two actual copies, the indexed center is the original
quotient label whenever the center is on the retained interior.
Only a genuine terminal or cut-off point can use the atlas
fallback. This is the selector shared by the reference density,
the local C² residual and preserving the original physical reads. -/
theorem c30rTod5_the_true_signed_filling_provides_one_center_selection_preserving_both_original_copies
    {Q E T : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set Q} {a : K→ℝ}
    (C : ActualFillingOriginalInteriorAndTerminalCharts a Q T E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel)
    (enter : ∀ x : K,0<a x→x∈(C.core x.val).source) :
    let D := C.closedWrittenDoubleCover.repackNative L
    ∃ S : ActualFillingDouble a→ActualFillingWrittenDoubleIndex Q T,
      (∀ p,p∈(D.chart (S p)).source) ∧
      ∀ (x : K) (side : Bool),0<a x→
        S (actualFillingDoubleIncl a side x)=.inl (side,x.val) := by
  classical
  intro D
  let J (p : ActualFillingDouble a) : ActualFillingWrittenDoubleIndex Q T :=
    .inl (decide (0<p.val.1),p.val.2.val)
  let S (p : ActualFillingDouble a) :=
    if p∈(D.chart (J p)).source then J p else D.index a p
  have good (p : ActualFillingDouble a) : p∈(D.chart (S p)).source := by
    by_cases G : p∈(D.chart (J p)).source
    · simpa only [S,if_pos G] using G
    · change p∈(D.chart (if p∈(D.chart (J p)).source then J p else D.index a p)).source
      rw [if_neg G]
      exact Classical.choose_spec (D.cover p)
  refine ⟨S,good,?_⟩
  intro x side X
  let p := actualFillingDoubleIncl a side x
  let i : ActualFillingWrittenDoubleIndex Q T := .inl (side,x.val)
  have xC : x∈(C.core x.val).source := enter x X
  have b : p∈(D.chart i).source := by
    change p∈(C.closedWrittenDoubleCover.repackNativeChart L i).source
    rw [C.closedWrittenDoubleCover.repackNativeChart_source L i]
    exact (C.originalChartReadsSameCopyAndExactJoin.1 side x.val x xC).1
  have sign : decide (0<p.val.1)=side := by
    cases side
    · change decide (0< -a x)=false
      simp [not_lt_of_ge (neg_nonpos.mpr X.le)]
    · change decide (0<a x)=true
      simp [X]
  have pi : J p=i := by
    dsimp only [J,i]
    rw [sign]
    rfl
  change (if p∈(D.chart (J p)).source then J p else D.index a p)=i
  rw [pi,if_pos b]


end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualSignedGenuineSharpPhysicalPieces.genuineSharpOnTheSamePrescribedNativeCharts

#print axioms EMClassification.Tod4.c30rTod5_the_true_signed_filling_provides_one_center_selection_preserving_both_original_copies
