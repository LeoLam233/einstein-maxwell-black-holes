import C30RSeatSpin.OriginalPhysicalSingularPrimitiveGivesOneSmoothMarkedLiftOfTheEntireOriginalAtlas
import C30RSeatSpin.OriginalPhysicalSingularCochainRespectsTheOriginalCollarDeformation
import integration_tod3.SpinActualTheCoherentSmoothQuaternionAtEveryTrueStarGivesARealFrameAndFibreCoordinatesOnTheWholeUncutOriginalTail

/-! A frame on the already registered whole original ADM chart is a
literal chart of the original Spin atlas. It needs no subdivision and
no connectedness hypothesis on its intersections. The entire finite
core and its genuine collar retraction feed this same physical lift. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Convexity Tod4 SpinClifford PairedGeometry RestHarmonic SpatialChartCovariance
open CategoryTheory Limits
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

universe u v
variable {M : Type u} [TopologicalSpace M]
variable {A : ActualSpatialMetricAtlas M} {o : RestActualSpatialClosedOrientedTwo A}

private theorem the_det_sign_of_the_same_physical_coframe
    (s : ℝ) (hs : s*s=1) (g : SpinRealMatrix)
    (sy : ∀i j,g i j=g j i) (po : ∀v : Tangent,v≠0→0<spinPhysicalQuadratic g v) :
    restMassActualDetOrientation (actualPhysicalOrientedSpinCoframe s g).det=s := by
  rw [(actual_same_metric_oriented_frame_pair s hs g sy po).2.2.2.2.1,
    rest_mass_actual_det_orientation_product]
  have hP := (actual_spin_coframe_gram_positive g sy po).2
  have P : restMassActualDetOrientation (actualSpinCoframe g).det=1 := by
    rw [restMassActualDetOrientation,abs_of_pos hP,div_self hP.ne']
  have S : restMassActualDetOrientation s=s := by
    have h : |s| * |s| = 1 := by rw [←abs_mul,hs,abs_one]
    have f : (|s| - 1) * (|s| + 1) = 0 := by nlinarith only [h]
    rcases mul_eq_zero.mp f with f | f
    · rw [restMassActualDetOrientation,sub_eq_zero.mp f,div_one]
    · linarith only [abs_nonneg s,f]
  rw [P,S,mul_one]

theorem the_same_smooth_marked_spin_lift_has_its_whole_original_uncut_ADM_frame_with_no_overlap_connectedness_premise
    (S : ActualC30RMarkedSpinLift A) (k : M)
    (hand : ∀p y,S.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y))
    (unit : ∀p y,y∈(A.chart p).target → o.sign p y*o.sign p y=1)
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) :
    Nonempty (ActualGenuineWholeTailSpinFrame S (A.chart k)) := by
  let e := A.chart k
  let Q (p : M) (y : SpaceModel) := S.lift k p (e.symm y)
  refine ⟨{
    Q := Q
    scalar := fun p=>S.smoothScalar k p
    vec := fun p j=>S.smoothVector k p j
    norm := ?_
    matrix := ?_
    compatible := ?_
  }⟩
  · intro p x hk hp
    change nativeSpinQNorm (S.lift k p (e.symm (e x)))=1
    rw [e.left_inv hk]
    exact S.unit k p x hk hp
  · intro p x hk hp
    let y := e x
    change nativeSpinQMatrix (S.lift k p (e.symm y))=
      actualSpinOrientedAnnularNormalize (actualSpinAnnulusPhysicalFrameCovectors S.asPhysicalPrelift e p y)
    have yi : e.symm y=x := e.left_inv hk
    rw [yi]
    have own : actualSpinAnnularForward e e=ᶠ[𝓝 y]id :=
      (e.open_target.eventually_mem (e.map_source hk)).mono (fun z hz=>e.right_inv hz)
    have J : actualSpinAnnularDerivative e e y=1 := by
      unfold actualSpinAnnularDerivative
      rw [own.fderiv_eq,fderiv_id]
      ext i j
      rw [actual_spatial_transfer_axis]
      change (if j=i then (1:ℝ) else 0)=_
      simp [Matrix.one_apply,eq_comm]
    have T : actualSpinAnnulusPhysicalFrameCovectors S.asPhysicalPrelift e k y=S.coframe k y := by
      change S.coframe k (actualSpinAnnularForward e e y)*actualSpinAnnularDerivative e e y=_
      have E : actualSpinAnnularForward e e y=y := e.right_inv (e.map_source hk)
      rw [E,J,Matrix.mul_one]
    have normT : actualSpinOrientedAnnularNormalize (actualSpinAnnulusPhysicalFrameCovectors S.asPhysicalPrelift e k y)=1 := by
      rw [T]
      unfold actualSpinOrientedAnnularNormalize
      have hy : y∈(A.chart k).target:=e.map_source hk
      rw [S.coframeMetric k y hy]
      have sign := the_det_sign_of_the_same_physical_coframe (o.sign k y) (unit k y hy)
        (A.metric k y) (sym k y hy) (pos k y hy)
      rw [hand k y,sign]
      exact (actual_same_metric_oriented_frame_pair _ (unit k y hy) _ (sym k y hy) (pos k y hy)).1
    have diff : DifferentiableAt ℝ (actualSpinAnnularForward e (A.chart k)) y :=
      A.transitionDiff k k x ⟨hk,hk⟩
    have H := actual_spin_the_independent_annular_chart_has_a_single_metric_gram_and_one_oriented_determinant_on_all_overlapping_stars
      S.asPhysicalPrelift e k p x hk hk hp diff
    rw [actual_spin_normalization_commutes_with_the_actual_oriented_gauge_of_an_annular_frame _ _ _
      H.1 H.2.1 H.2.2,normT,Matrix.mul_one]
    rfl
  · intro p q x hk hp hq
    change nativeSpinQProduct (S.lift p q x) (S.lift k p (e.symm (e x)))=S.lift k q (e.symm (e x))
    rw [e.left_inv hk]
    exact S.cocycle k p q x hk hp hq

theorem the_original_physical_cut_relative_group_and_true_sphere_frames_give_the_same_whole_smooth_spin_atlas_and_its_literal_uncut_ADM_frame
    {Y : Type u} {I : Type v} [TopologicalSpace Y] [T2Space M] [CompactSpace Y]
    (P : ActualOriginalPhysicalSingularSpinChoices A o)
    (C : I→ActualTopologicalProductCollar M Y) (b : I→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set M) ((C j).U : Set M))) (J : Finset I)
    (rel : IsZero (originalRelativeSingularH2 (nativeActualCoreBoundary C b J)))
    (p : J→M)
    (sameCut : ∀i y,actualOriginalCutSphereInItsUnchangedPhysicalCarrier C b hb sep J i y∈(A.chart (p i)).source)
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀p y,y∈(A.chart p).target → o.sign p y*o.sign p y=1)
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ADMpoint : M) :
    ∃ S : ActualC30RMarkedSpinLift A,
      (∀p y,S.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame S (A.chart ADMpoint)) := by
  obtain ⟨a,ha⟩:=the_same_actual_original_cut_and_its_relative_two_group_give_one_singular_coboundary_on_the_entire_unchanged_physical_carrier
    P C b hb sep J rel p sameCut unit sym pos diff
  obtain ⟨S,read⟩:=the_actual_original_singular_spin_primitive_gives_one_smooth_marked_lift_of_the_entire_original_physical_frame_atlas
    P a ha connected unit sym pos diff
  exact ⟨S,read,the_same_smooth_marked_spin_lift_has_its_whole_original_uncut_ADM_frame_with_no_overlap_connectedness_premise
    S ADMpoint read unit sym pos⟩

#print axioms the_same_smooth_marked_spin_lift_has_its_whole_original_uncut_ADM_frame_with_no_overlap_connectedness_premise
#print axioms the_original_physical_cut_relative_group_and_true_sphere_frames_give_the_same_whole_smooth_spin_atlas_and_its_literal_uncut_ADM_frame
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
