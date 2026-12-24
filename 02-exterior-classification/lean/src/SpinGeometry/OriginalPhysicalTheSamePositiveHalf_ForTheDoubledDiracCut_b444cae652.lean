import integration_tod3.SpinActualMarkedDiracVariableScalar
import integration_tod3.SpinActualTheCoherentSmoothQuaternionAtEveryTrueStarGivesARealFrameAndFibreCoordinatesOnTheWholeUncutOriginalTail

/-! The original positive physical Spin bundle is unchanged by an
arbitrary off-target representative. This lets the finite doubled
Dirac cut use its literal full coordinate functions while comparing
the two actual coframes only where the original written charts are
defined. Quaternion transitions and every physical gradient stay
those of the given positive half. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function Tod4
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

universe u v
variable {Q : Type u} {X : Type v} [TopologicalSpace Q] [TopologicalSpace X]

private def actualSpinCoframeRepresentativeFromItsTrueChart
    {P : ActualSpatialMetricAtlas Q} (L : ActualC30RMarkedSpinLift P)
    (frame : Q→SpaceModel→SpinRealMatrix)
    (same : ∀q y,y∈(P.chart q).target→frame q y=L.coframe q y) :
    ActualC30RMarkedSpinLift P where
  coframe := frame
  coframeMetric := by
    intro p y hy
    rw [same _ _ hy]
    exact L.coframeMetric p y hy
  coframeSmooth := by
    intro p i j
    exact (L.coframeSmooth p i j).congr fun y hy=>congrArg (fun B : SpinRealMatrix=>B i j) (same p y hy)
  lift := L.lift
  unit := L.unit
  identity := L.identity
  reverse := L.reverse
  cocycle := L.cocycle
  physical := by
    intro p q x hp hq
    rw [same q _ ((P.chart q).map_source hq),same p _ ((P.chart p).map_source hp)]
    exact L.physical p q x hp hq
  smoothScalar := L.smoothScalar
  smoothVector := L.smoothVector

theorem the_one_actual_positive_half_spin_keeps_its_native_lifts_and_gradients_while_aligning_only_the_off_target_coframe_representatives_for_the_signed_dirac_cut
    (A : ActualSpatialMetricAtlas X) (P : ActualSpatialMetricAtlas Q)
    (F : ActualC30RMarkedSpinLift A) (L : ActualC30RMarkedSpinLift P)
    (U : Set X) (e : U≃ₜ Q)
    (same : ∀p : U,∀y∈(P.chart (e p)).target,F.coframe p.val y=L.coframe (e p) y) :
    ∃ G : ActualC30RMarkedSpinLift P,
      (∀p : U,F.coframe p.val=G.coframe (e p)) ∧ G.lift=L.lift ∧
      (∀q y,y∈(P.chart q).target→G.coframe q y=L.coframe q y) ∧
      ∀q (a : SpaceModel→ℝ) y,y∈(P.chart q).target→
        G.nativeScalarGradient q a y=L.nativeScalarGradient q a y := by
  let frame (q : Q) := F.coframe (e.symm q).val
  have agree (q : Q) (y : SpaceModel) (hy : y∈(P.chart q).target) :
      frame q y=L.coframe q y := by
    have hz : y∈(P.chart (e (e.symm q))).target := by simpa only [e.apply_symm_apply] using hy
    have f := same (e.symm q) y hz
    simpa only [frame,e.apply_symm_apply] using f
  let G := actualSpinCoframeRepresentativeFromItsTrueChart L frame agree
  refine ⟨G,?_,rfl,agree,?_⟩
  · intro p
    change F.coframe p.val=F.coframe (e.symm (e p)).val
    rw [e.symm_apply_apply]
  · intro q a y hy
    unfold ActualC30RMarkedSpinLift.nativeScalarGradient
    change (∑ i,(fderiv ℝ a y (endUnitAxis i)) • actualMarkedFrameRow (frame q y) i)=_
    rw [agree q y hy]


open EMClassification.Tod3.SpinObstruction

theorem the_same_actual_marked_adm_tail_quaternion_frame_is_preserved_by_changing_only_unwritten_coframe_representatives
    {P : ActualSpatialMetricAtlas Q}
    (F G : ActualC30RMarkedSpinLift P)
    (frame : ∀q y,y∈(P.chart q).target→G.coframe q y=F.coframe q y)
    (lift : G.lift=F.lift)
    (e : OpenPartialHomeomorph Q SpaceModel)
    (L : ActualGenuineWholeTailSpinFrame F e) :
    ∃ K : ActualGenuineWholeTailSpinFrame G e,K.Q=L.Q := by
  refine ⟨⟨L.Q,L.scalar,L.vec,L.norm,?_,?_⟩,rfl⟩
  · intro p x hE hp
    rw [L.matrix p x hE hp]
    congr 1
    unfold actualSpinAnnulusPhysicalFrameCovectors
    have h : actualSpinAnnularForward e (P.chart p) (e x)∈(P.chart p).target := by
      change P.chart p (e.symm (e x))∈(P.chart p).target
      rw [e.left_inv hE]
      exact (P.chart p).map_source hp
    change F.coframe p (actualSpinAnnularForward e (P.chart p) (e x))*_=
      G.coframe p (actualSpinAnnularForward e (P.chart p) (e x))*_
    rw [frame p _ h]
  · intro p q x hE hp hq
    rw [lift]
    exact L.compatible p q x hE hp hq

#print axioms the_same_actual_marked_adm_tail_quaternion_frame_is_preserved_by_changing_only_unwritten_coframe_representatives

#print axioms the_one_actual_positive_half_spin_keeps_its_native_lifts_and_gradients_while_aligning_only_the_off_target_coframe_representatives_for_the_signed_dirac_cut
end
end EMClassification.Tod3.SpinClifford

