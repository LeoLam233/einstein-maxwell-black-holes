import integration_tod3.SpinActualTheSameGlobalPhysicalSpinLiftReexpressesAllQuaternionsInEachOriginalMeasuringChart
import integration_tod3.SpinActualTheAnnularNormalizedFrameEqualsTheActualOriginalMetricRotationIncludingTheOriginalDOCOrientation

/-! Two restrictions of the same original physical metric atlas use the
same Gram and Hodge orientation, even when their centers were selected
differently. The capped mesh may construct the topology in one atlas
while the Gauss proof runs in each original measuring chart. This
produces all genuine comparisons, without an independent rotation. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Metric Matrix Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 19000000

variable {M : Type*} [TopologicalSpace M]

private theorem actualSpinWrittenOverlapOfTwoRestrictionsSub
    (e f : OpenPartialHomeomorph M SpaceModel) (U V : Set M) :
    (actualSpinAnnularChartOverlap (e.restr U) (f.restr V) : Set SpaceModel) ⊆
      actualSpinAnnularChartOverlap e f := by
  intro y hy
  change y∈(e.restr U).target ∧ (e.restr U).symm y∈(f.restr V).source at hy
  rw [OpenPartialHomeomorph.restr_target,OpenPartialHomeomorph.restr_symm_apply,
    OpenPartialHomeomorph.restr_source] at hy
  exact ⟨hy.1.1,hy.2.1⟩

theorem actual_spin_two_literal_native_restrictions_have_their_original_entire_smooth_mixed_chart_change
    (e f : OpenPartialHomeomorph M SpaceModel) (U V : Set M)
    (d : ContDiffOn ℝ ∞ (actualSpinAnnularForward e f) (actualSpinAnnularChartOverlap e f)) :
    ContDiffOn ℝ ∞ (actualSpinAnnularForward (e.restr U) (f.restr V))
      (actualSpinAnnularChartOverlap (e.restr U) (f.restr V)) := by
  have equal:actualSpinAnnularForward (e.restr U) (f.restr V)=actualSpinAnnularForward e f:=by
    funext y
    simp only [actualSpinAnnularForward,OpenPartialHomeomorph.restr_apply,OpenPartialHomeomorph.restr_symm_apply]
  rw [equal]
  exact d.mono (actualSpinWrittenOverlapOfTwoRestrictionsSub e f U V)

theorem actual_spin_one_previously_constructed_spin_structure_matches_the_original_Hodge_coframe_in_every_own_measuring_room_and_one_whole_distinguished_end
    (A C B : ActualSpatialMetricAtlas M) (F : ActualC30RMarkedSpinLift C)
    (o : RestActualSpatialClosedOrientedTwo A)
    (s : M→M) (V U : M→Set M)
    (oldchart : ∀ p,C.chart p=(A.chart (s p)).restr (V p))
    (ownchart : ∀ p,B.chart p=(A.chart p).restr (U p))
    (owngram : ∀ p,B.metric p=A.metric p)
    (hand : ∀ p y,F.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign (s p) y) (A.metric (s p) y))
    (unit : ∀ p y,y∈(A.chart p).target→ o.sign p y*o.sign p y=1)
    (sy : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (po : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (endPoint : M) {J : Set ℝ} (Jc : Convex ℝ J)
    (endBand : (B.chart endPoint).source≃ₜ J×ActualEndUnitSphere)
    (balls : ∀ p,p≠endPoint→∃ r : ℝ,0<r ∧ (B.chart p).target=Metric.ball (A.chart p p) r) :
    ∃ G : ActualC30RMarkedSpinLift B,
      ∀ p y,G.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y) := by
  classical
  let S := fun p y=>actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)
  have oldMember (k x : M) (hx : x∈(C.chart k).source) :
      x∈(A.chart (s k)).source := by
    rw [oldchart,OpenPartialHomeomorph.restr_source] at hx
    exact hx.1
  have ownMember (p x : M) (hx : x∈(B.chart p).source) :
      x∈(A.chart p).source := by
    rw [ownchart,OpenPartialHomeomorph.restr_source] at hx
    exact hx.1
  have ownTarget (p : M) : (B.chart p).target ⊆ (A.chart p).target := by
    rw [ownchart,OpenPartialHomeomorph.restr_target]
    exact inter_subset_left
  have ownRead (p x : M) : B.chart p x=A.chart p x := by rw [ownchart,OpenPartialHomeomorph.restr_apply]
  have oldRead (p x : M) : C.chart p x=A.chart (s p) x := by rw [oldchart,OpenPartialHomeomorph.restr_apply]
  have mixed (p k : M) :
      ContDiffOn ℝ ∞ (actualSpinAnnularForward (B.chart p) (C.chart k)) (actualSpinAnnularChartOverlap (B.chart p) (C.chart k)) ∧
      ContDiffOn ℝ ∞ (actualSpinAnnularForward (C.chart k) (B.chart p)) (actualSpinAnnularChartOverlap (C.chart k) (B.chart p)) := by
    rw [oldchart,ownchart]
    exact ⟨actual_spin_two_literal_native_restrictions_have_their_original_entire_smooth_mixed_chart_change
      _ _ _ _ (sm p (s k)),
      actual_spin_two_literal_native_restrictions_have_their_original_entire_smooth_mixed_chart_change
      _ _ _ _ (sm (s k) p)⟩
  have sameSmooth : ∀ p q,ContDiffOn ℝ ∞ (B.transition p q) (B.spinOverlap p q) := by
    intro p q
    change ContDiffOn ℝ ∞ (actualSpinAnnularForward (B.chart p) (B.chart q))
      (actualSpinAnnularChartOverlap (B.chart p) (B.chart q))
    rw [ownchart p,ownchart q]
    exact actual_spin_two_literal_native_restrictions_have_their_original_entire_smooth_mixed_chart_change
      _ _ _ _ (sm p q)
  have refs (p : M) :
      ∃ Q : M→SpaceModel→NativeSpinQuaternion,
        (∀ k,ContDiffOn ℝ ∞ (fun y=>(Q k y).1) (actualSpinAnnularChartOverlap (B.chart p) (C.chart k))) ∧
        (∀ k i,ContDiffOn ℝ ∞ (fun y=>(Q k y).2 i) (actualSpinAnnularChartOverlap (B.chart p) (C.chart k))) ∧
        (∀ k x,x∈(B.chart p).source→x∈(C.chart k).source→nativeSpinQNorm (Q k (B.chart p x))=1 ∧
          nativeSpinQMatrix (Q k (B.chart p x))=
            actualSpinOrientedAnnularNormalize (actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift (B.chart p) k (B.chart p x))) ∧
        ∀ i j x,x∈(B.chart p).source→x∈(C.chart i).source→x∈(C.chart j).source→
          nativeSpinQProduct (F.lift i j x) (Q i (B.chart p x))=Q j (B.chart p x) := by
    by_cases eq : p=endPoint
    · subst p
      exact actual_spin_the_written_spherical_band_of_any_native_spin_lift_has_coherent_smooth_comparisons_on_all_original_overlaps
        F (B.chart endPoint) Jc endBand ⟨endPoint,B.memSource endPoint⟩
          (fun k=>(mixed endPoint k).1) (fun k=>(mixed endPoint k).2)
    · obtain ⟨r,rp,hr⟩ := balls p eq
      letI : ContractibleSpace (Metric.ball (A.chart p p) r) :=
        (convex_ball (A.chart p p) r).contractibleSpace ⟨_,Metric.mem_ball_self rp⟩
      letI : SimplyConnectedSpace (B.chart p).target := hr.symm ▸ inferInstanceAs
        (SimplyConnectedSpace (Metric.ball (A.chart p p) r))
      letI : LocallyPathConnectedSpace (B.chart p).target := (B.chart p).open_target.locallyPathConnectedSpace
      exact actual_spin_the_same_spin_structure_has_one_smooth_quaternion_reference_on_any_genuine_simply_connected_coordinate
        F (B.chart p) ⟨B.chart p p,(B.chart p).map_source (B.memSource p)⟩
          (fun k=>(mixed p k).1) (fun k=>(mixed p k).2)
  choose Q sc vc read law using refs
  have gram (p : M) (y : SpaceModel) (hy : y∈(B.chart p).target) : (S p y).transpose*S p y=B.metric p y := by
    have ay := ownTarget p hy
    rw [owngram]
    exact (actual_same_metric_oriented_frame_pair _ (unit p y ay) _ (sy p y ay) (po p y ay)).2.2.1
  have Csm (p : M) (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>S p y i j) (B.chart p).target := by
    intro y hy
    have ay := ownTarget p hy
    have D₀ (a b : Ix3) : ContDiffAt ℝ ∞ (fun z=>actualSpinFrameOrientation (o.sign p z) a b) y :=
      (contDiffAt_const (c:=actualSpinFrameOrientation (o.sign p y) a b)).congr_of_eventuallyEq
        ((o.signLocal p y ay).mono (fun z hz=>congrArg (fun t : ℝ=>actualSpinFrameOrientation t a b) hz))
    have D₁ (a b : Ix3) : ContDiffAt ℝ ∞ (fun z=>actualSpinCoframe (A.metric p z) a b) y :=
      ((actual_native_spin_frames_smooth _ _ (A.metricSmooth p) (sy p) (po p)).1 a b y ay).contDiffAt
        ((A.chart p).open_target.mem_nhds ay)
    exact (actual_spin_real_matrix_product_smooth _ _ y D₀ D₁ i j).contDiffWithinAt
  have tensor (p k x : M) (hp : x∈(B.chart p).source) (hk : x∈(C.chart k).source) :
      F.coframe k (C.chart k x)*actualSpinAnnularDerivative (B.chart p) (C.chart k) (B.chart p x)=
        nativeSpinQMatrix (Q p k (B.chart p x))*S p (B.chart p x) := by
    let y := A.chart p x
    let v := s k
    let P := A.signedSpinRotation o p v y
    let T := actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift (B.chart p) k (B.chart p x)
    have px : x∈(A.chart p).source := ownMember p x hp
    have vx : x∈(A.chart v).source := oldMember k x hk
    have hy : y∈(A.spinOverlap p v : Set SpaceModel) := by
      refine ⟨(A.chart p).map_source px,?_⟩
      change (A.chart p).symm (A.chart p x)∈(A.chart v).source
      rwa [(A.chart p).left_inv px]
    have phys := (A.actual_signed_frame_smooth_overlap_rotation o unit sy po sm p v).2 y hy
    have coord : A.transition p v y=A.chart v x := A.transition_reads px
    have row : T=P*S p y := by
      change F.coframe k (C.chart k ((B.chart p).symm (B.chart p x)))*
        actualSpinAnnularDerivative (B.chart p) (C.chart k) (B.chart p x)=_
      rw [(B.chart p).left_inv hp,ownRead,oldRead,hand]
      have deriv : actualSpinAnnularDerivative (B.chart p) (C.chart k) y=
          actualSpatialJacobian (A.transition p v) y := by
        unfold actualSpinAnnularDerivative
        rw [ownchart,oldchart]
        apply congrArg (fun k:SpaceModel→SpaceModel=>actualSpatialTransferMatrix (fderiv ℝ k y))
        funext z
        simp only [actualSpinAnnularForward,OpenPartialHomeomorph.restr_apply,
          OpenPartialHomeomorph.restr_symm_apply,ActualSpatialMetricAtlas.transition,Function.comp_apply,v]
      rw [deriv]
      simpa only [coord] using phys.2.2
    have normal := actual_spin_determinant_normalization_recovers_the_exact_given_oriented_frame_not_only_its_unoriented_Gram
      T P (A.metric p y) (o.sign p y) (unit _ _ hy.1) phys.1 phys.2.1 (sy _ _ hy.1) (po _ _ hy.1) row
    have Tread : T=F.coframe k (C.chart k x)*actualSpinAnnularDerivative (B.chart p) (C.chart k) (B.chart p x) := by
      change F.coframe k (C.chart k ((B.chart p).symm (B.chart p x)))*_=_
      rw [(B.chart p).left_inv hp]
    rw [←Tread,(read p k x hp hk).2,normal.2.2,ownRead,row]
  let D : ActualSpinComparisonInEachGenuinePhysicalCoordinate F B := {
    coframe := S
    gram := gram
    coframeSmooth := Csm
    Q := Q
    norm := fun p k x hp hk=>(read p k x hp hk).1
    coherent := law
    physical := tensor
    qScalar := sc
    qVector := vc
    forward := fun p k=>(mixed p k).1
    backward := fun p k=>(mixed p k).2 }
  obtain ⟨G,h,_⟩ := actual_spin_same_physical_quaternions_give_a_global_lift_in_all_genuine_measuring_coordinates F D sameSmooth
  exact ⟨G,fun p y=>congrFun (congrFun h p) y⟩

#print axioms actual_spin_two_literal_native_restrictions_have_their_original_entire_smooth_mixed_chart_change
#print axioms actual_spin_one_previously_constructed_spin_structure_matches_the_original_Hodge_coframe_in_every_own_measuring_room_and_one_whole_distinguished_end
end
end EMClassification.Tod3.SpinObstruction