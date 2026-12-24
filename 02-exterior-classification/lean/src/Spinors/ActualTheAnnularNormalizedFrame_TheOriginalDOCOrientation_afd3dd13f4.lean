import integration_tod3.SpinActualTheActualSeparateSphericalCollarCreatesItsOwnOrientedReferenceWithoutATensorFrameAssumption
import integration_tod3.SpinActualFullSignedOverlapLift
import integration_tod3.SpinActualReindexedPhysicalGoodCoverPreservesTheOriginalMetricVolumeAndSpinTransitions
import integration_tod3.SpinActualSameCoframeCollarUniqueness

namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5900000

theorem actual_spin_determinant_normalization_recovers_the_exact_given_oriented_frame_not_only_its_unoriented_Gram
    (T W g:SpinRealMatrix) (s:ℝ) (unit:s*s=1) (ort:W.transpose*W=1) (proper:W.det=1)
    (sy:∀i j,g i j=g j i) (po:∀v:Tangent,v≠0→0<spinPhysicalQuadratic g v)
    (writes:T=W*actualPhysicalOrientedSpinCoframe s g):
    T.transpose*T=g ∧ restMassActualDetOrientation T.det=s ∧ actualSpinOrientedAnnularNormalize T=W:=by
  let P:=actualPhysicalOrientedSpinCoframe s g
  have Pk:=actual_same_metric_oriented_frame_pair s unit g sy po
  dsimp only at Pk
  have gram:T.transpose*T=g:=by
    rw [writes,Matrix.transpose_mul]
    change (P.transpose*W.transpose)*(W*P)=g
    calc _=P.transpose*(W.transpose*W)*P:=by noncomm_ring
         _=g:=by rw [ort,Matrix.mul_one];exact Pk.2.2.1
  have p0:0<(actualSpinCoframe g).det:=(actual_spin_coframe_gram_positive g sy po).2
  have det:T.det=s*(actualSpinCoframe g).det:=by rw [writes,Matrix.det_mul,proper,one_mul,Pk.2.2.2.2.1]
  have pm:s=1 ∨ s= -1:=by
    have eq:(s-1)*(s+1)=0:=by nlinarith only [unit]
    rcases mul_eq_zero.mp eq with e|e
    · left;linarith
    · right;linarith
  have orient:restMassActualDetOrientation T.det=s:=by
    rw [restMassActualDetOrientation,det,abs_mul,abs_of_pos p0]
    rcases pm with e|e
    · rw [e,abs_one,one_mul,div_self p0.ne']
    · rw [e,abs_neg,abs_one,neg_one_mul,one_mul,neg_div,div_self p0.ne']
  refine ⟨gram,orient,?_⟩
  rw [actualSpinOrientedAnnularNormalize,gram,orient,writes,Matrix.mul_assoc,Pk.1,Matrix.mul_one]

variable {M J:Type*} [TopologicalSpace M]
theorem actual_spin_the_annular_quaternion_whose_square_is_the_native_normalization_reads_the_actual_whole_chart_with_the_same_four_dimensional_orientation
    (A:ActualSpatialMetricAtlas M) (o:RestActualSpatialClosedOrientedTwo A) (owner:J→M) (sel:M→J)
    (covers:∀x,x∈(A.chart (owner (sel x))).source)
    (F:ActualC30RMarkedSpinLift (A.actualSelectPhysicalCover owner sel covers))
    (unit:∀p y,y∈(A.chart p).target→ o.sign p y*o.sign p y=1)
    (sy:∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (po:∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (sm:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (native:∀p y,F.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign (owner (sel p)) y) (A.metric (owner (sel p)) y))
    (e p x:M) (hx:x∈(A.chart e).source) (hp:x∈(A.chart (owner (sel p))).source):
    let y:=A.chart e x
    let v:=owner (sel p)
    let T:=actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift (A.chart e) p y
    T.transpose*T=A.metric e y ∧ restMassActualDetOrientation T.det=o.sign e y ∧
      actualSpinOrientedAnnularNormalize T=A.signedSpinRotation o e v y ∧
      actualSpinOrientedAnnularNormalize T*actualPhysicalOrientedSpinCoframe (o.sign e y) (A.metric e y)=T:=by
  intro y v T
  have src:y∈(A.spinOverlap e v:Set SpaceModel):=⟨(A.chart e).map_source hx,by change (A.chart e).symm (A.chart e x)∈(A.chart v).source;rwa [(A.chart e).left_inv hx]⟩
  have R:=(A.actual_signed_frame_smooth_overlap_rotation o unit sy po sm e v).2 y src
  dsimp only at R
  have read:T=A.signedSpinRotation o e v y*actualPhysicalOrientedSpinCoframe (o.sign e y) (A.metric e y):=by
    change F.coframe p (A.transition e v y)*actualSpatialJacobian (A.transition e v) y=_
    rw [native];exact R.2.2
  have all:=actual_spin_determinant_normalization_recovers_the_exact_given_oriented_frame_not_only_its_unoriented_Gram T _ _ _ (unit e y src.1) R.1 R.2.1 (sy e y src.1) (po e y src.1) read
  exact ⟨all.1,all.2.1,all.2.2,by rw [all.2.2];exact read.symm⟩

#print axioms actual_spin_the_annular_quaternion_whose_square_is_the_native_normalization_reads_the_actual_whole_chart_with_the_same_four_dimensional_orientation
end
end EMClassification.Tod3.SpinObstruction