import integration_tod3.SpinActualTheOneWrittenSphericalCollarReceivesTheSameSmoothSpinLiftOnEveryOriginalChartWithoutAGoodCover
import integration_tod3.SpinActualNativeMetricLocalExtension

/-! The reference on a genuine connected annulus has exactly one
handedness, read from the native spin coframes. This sign is local
constant in every physical old frame and the frames agree on every
overlap. The same annular Gram then determines its smooth oriented
coframe and both exact Jacobian/quaternion comparison identities. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Matrix Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_one_true_connected_annular_room_has_a_single_original_handedness_from_its_native_spin_lift
    (F : ActualC30RMarkedSpinLift A) (e : OpenPartialHomeomorph M SpaceModel)
    (base : e.source) (conn : IsPreconnected e.source)
    (fwd : ∀ p,ContDiffOn ℝ ∞ (actualSpinAnnularForward e (A.chart p)) (actualSpinAnnularChartOverlap e (A.chart p)))
    (back : ∀ p,ContDiffOn ℝ ∞ (actualSpinAnnularForward (A.chart p) e) (actualSpinAnnularChartOverlap (A.chart p) e)) :
    ∃ s : ℝ,s*s=1 ∧
      ∀ p x,x∈e.source→x∈(A.chart p).source→
        restMassActualDetOrientation (actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift e p (e x)).det=s := by
  let T (p : M) := actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift e p
  let U (p : M) := actualSpinAnnularChartOverlap e (A.chart p)
  let sign (p : M) (y : SpaceModel) := restMassActualDetOrientation (T p y).det
  have mem (a b : OpenPartialHomeomorph M SpaceModel) (x : M) (ha : x∈a.source) (hb : x∈b.source) :
      a x∈(actualSpinAnnularChartOverlap a b : Set SpaceModel) := by
    refine ⟨a.map_source ha,?_⟩
    change a.symm (a x)∈b.source
    rwa [a.left_inv ha]
  have gd (p x : M) (he : x∈e.source) (hp : x∈(A.chart p).source) :
      DifferentiableAt ℝ (actualSpinAnnularForward e (A.chart p)) (e x) :=
    ((fwd p _ (mem _ _ x he hp)).contDiffAt ((U p).isOpen.mem_nhds (mem _ _ x he hp))).differentiableAt (by simp)
  have gd' (p x : M) (he : x∈e.source) (hp : x∈(A.chart p).source) :
      DifferentiableAt ℝ (actualSpinAnnularForward (A.chart p) e) (A.chart p x) :=
    ((back p _ (mem _ _ x hp he)).contDiffAt ((actualSpinAnnularChartOverlap _ _).isOpen.mem_nhds
      (mem _ _ x hp he))).differentiableAt (by simp)
  have unit (p x : M) (he : x∈e.source) (hp : x∈(A.chart p).source) : IsUnit (T p (e x)).det := by
    have d := congrArg Matrix.det (actual_spin_the_two_real_annular_reading_directions_have_mutually_inverse_jacobians
      e (A.chart p) x he hp (gd p x he hp) (gd' p x he hp)).2
    rw [Matrix.det_mul,Matrix.det_one] at d
    have Ju : IsUnit (actualSpinAnnularDerivative e (A.chart p) (e x)).det := by
      apply isUnit_iff_ne_zero.mpr
      intro bad
      rw [bad,zero_mul] at d
      exact zero_ne_one d
    change IsUnit (F.coframe p (A.chart p (e.symm (e x)))*actualSpinAnnularDerivative e (A.chart p) (e x)).det
    rw [e.left_inv he,Matrix.det_mul]
    exact (F.asPhysicalPrelift.actual_coframe_rank p _ ((A.chart p).map_source hp)).mul Ju
  have same (p q x : M) (he : x∈e.source) (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
      sign p (e x)=sign q (e x) := by
    have d := (actual_spin_the_independent_annular_chart_has_a_single_metric_gram_and_one_oriented_determinant_on_all_overlapping_stars
      F.asPhysicalPrelift e p q x he hp hq (gd p x he hp)).2.2
    exact congrArg restMassActualDetOrientation d.symm
  have Tsm (p : M) (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>T p y a b) (U p) := by
    apply actual_native_spin_matrix_product_smooth _ _ _ _ _ a b
    · intro i j
      apply (F.coframeSmooth p i j).comp (fwd p)
      exact fun _ hy=>(A.chart p).map_source hy.2
    · exact actual_spin_the_real_annular_derivative_is_smooth_on_its_entire_true_native_domain e (A.chart p) (fwd p)
  let sg (x : M) := sign x (e x)
  have signLoc (x : M) (he : x∈e.source) : sg=ᶠ[𝓝 x] fun _=>sg x := by
    have px := A.memSource x
    have z := mem e (A.chart x) x he px
    have S := actual_spin_real_matrix_det_smooth (T x) (e x)
      (fun a b=>(Tsm x a b _ z).contDiffAt ((U x).isOpen.mem_nhds z))
    have loc := (rest_mass_actual_det_orientation_locally_constant
      (fun y=>(T x y).det) (e x) S.continuousAt (isUnit_iff_ne_zero.mp (unit x x he px))).comp_tendsto (e.continuousAt he)
    filter_upwards [loc,e.open_source.eventually_mem he,(A.chart x).open_source.eventually_mem px] with y E hy oy
    change sign x (e y)=sign x (e x) at E
    change sign y (e y)=sign x (e x)
    rw [same y x y hy (A.memSource y) oy,E]
  refine ⟨sg base.val,rest_mass_actual_det_orientation_squared (isUnit_iff_ne_zero.mp
    (unit base.val base.val base.property (A.memSource base.val))),?_⟩
  intro p x he hp
  exact (same p x x he hp (A.memSource x)).trans
    (actual_discrete_charge_constant_on_true_connected_patch e.source sg signLoc conn he base.property)

theorem actual_spin_the_true_annular_coframe_reads_the_exact_pulled_original_metric_instead_of_an_independent_Gram
    (F : ActualC30RMarkedSpinLift A) (e : OpenPartialHomeomorph M SpaceModel) (p x : M)
    (he : x∈e.source) (hp : x∈(A.chart p).source) :
    let T := actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift e p (e x)
    T.transpose*T=actualNativeSpatialMetricPull (A.metric p) (actualSpinAnnularForward e (A.chart p)) (e x) := by
  intro T
  let J := actualSpinAnnularDerivative e (A.chart p) (e x)
  let P := F.coframe p (A.chart p x)
  have t : T=P*J := by
    change F.coframe p (A.chart p (e.symm (e x)))*_=_
    rw [e.left_inv he]
  have G := F.coframeMetric p _ ((A.chart p).map_source hp)
  rw [t,Matrix.transpose_mul]
  calc
    _=J.transpose*(P.transpose*P)*J := by noncomm_ring
    _=_ := by
      change J.transpose*(P.transpose*P)*J=J.transpose*A.metric p (A.chart p (e.symm (e x)))*J
      rw [e.left_inv he,G]

theorem actual_spin_the_actual_annular_spin_comparison_and_its_conjugate_identify_both_real_coframe_changes
    (F : ActualC30RMarkedSpinLift A) (e : OpenPartialHomeomorph M SpaceModel)
    (H : ActualGenuineWholeTailSpinFrame F e) (p x : M)
    (he : x∈e.source) (hp : x∈(A.chart p).source)
    (g : SpinRealMatrix) (s : ℝ) (s₂ : s*s=1)
    (sym : ∀ i j,g i j=g j i) (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic g v)
    (de : DifferentiableAt ℝ (actualSpinAnnularForward e (A.chart p)) (e x))
    (di : DifferentiableAt ℝ (actualSpinAnnularForward (A.chart p) e) (A.chart p x)) :
    let T := actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift e p (e x)
    let C := actualPhysicalOrientedSpinCoframe s g
    let Q := H.Q p (e x)
    T.transpose*T=g →
    restMassActualDetOrientation T.det=s →
    F.coframe p (A.chart p x)*actualSpinAnnularDerivative e (A.chart p) (e x)=nativeSpinQMatrix Q*C ∧
      C*actualSpinAnnularDerivative (A.chart p) e (A.chart p x)=
        nativeSpinQMatrix (nativeSpinQConj Q)*F.coframe p (A.chart p x) := by
  intro T C Q gram orient
  let J := actualSpinAnnularDerivative e (A.chart p) (e x)
  let K := actualSpinAnnularDerivative (A.chart p) e (A.chart p x)
  let P := F.coframe p (A.chart p x)
  have Tread : T=P*J := by
    change F.coframe p (A.chart p (e.symm (e x)))*_=_
    rw [e.left_inv he]
  have inv : J*K=1 := (actual_spin_the_two_real_annular_reading_directions_have_mutually_inverse_jacobians
    e (A.chart p) x he hp de di).2
  have nw : nativeSpinQMatrix Q=actualSpinOrientedAnnularNormalize T := H.matrix p x he hp
  have forw : P*J=nativeSpinQMatrix Q*C := by
    rw [←Tread,nw,actualSpinOrientedAnnularNormalize,gram,orient,Matrix.mul_assoc]
    have invC := (actual_same_metric_oriented_frame_pair s s₂ g sym pos).2.1
    change T=T*(actualPhysicalOrientedSpinFrame s g*actualPhysicalOrientedSpinCoframe s g)
    rw [invC,Matrix.mul_one]
  have idR : nativeSpinQMatrix (nativeSpinQConj Q)*nativeSpinQMatrix Q=1 := by
    rw [←actual_spin_quaternion_real_rotation_composes,(actual_native_spin_quaternion_action_unit_inverse Q (H.norm p x he hp)).2,
      actual_native_quaternion_matrix_one]
  refine ⟨forw,?_⟩
  calc
    C*K=(nativeSpinQMatrix (nativeSpinQConj Q)*nativeSpinQMatrix Q*C)*K := by rw [idR,Matrix.one_mul]
    _=nativeSpinQMatrix (nativeSpinQConj Q)*(P*(J*K)) := by
      rw [Matrix.mul_assoc (nativeSpinQMatrix _) _ C,←forw]
      noncomm_ring
    _=_ := by rw [inv,Matrix.mul_one]

theorem actual_spin_one_given_physical_annular_Gram_and_its_true_sign_make_all_cutoff_smooth_seam_spin_transition_rows
    (F : ActualC30RMarkedSpinLift A) (e : OpenPartialHomeomorph M SpaceModel)
    {J : Set ℝ} (Jc : Convex ℝ J) (band : e.source≃ₜ J×ActualEndUnitSphere) (base : e.source)
    (fwd : ∀ p,ContDiffOn ℝ ∞ (actualSpinAnnularForward e (A.chart p)) (actualSpinAnnularChartOverlap e (A.chart p)))
    (back : ∀ p,ContDiffOn ℝ ∞ (actualSpinAnnularForward (A.chart p) e) (actualSpinAnnularChartOverlap (A.chart p) e))
    (h : SpatialCov2) (s : ℝ) (s₂ : s*s=1)
    (hs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) e.target)
    (sym : ∀ y∈e.target,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈e.target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (gram : ∀ p x,x∈e.source→x∈(A.chart p).source→
      h (e x)=actualNativeSpatialMetricPull (A.metric p) (actualSpinAnnularForward e (A.chart p)) (e x))
    (sign : ∀ p x,x∈e.source→x∈(A.chart p).source→
      restMassActualDetOrientation (actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift e p (e x)).det=s) :
    let C := fun y=>actualPhysicalOrientedSpinCoframe s (h y)
    (∀ y∈e.target,(C y).transpose*C y=h y) ∧
    (∀ i j,ContDiffOn ℝ ∞ (fun y=>C y i j) e.target) ∧
    ∃ H : ActualGenuineWholeTailSpinFrame F e,
      ∀ p x,x∈e.source→x∈(A.chart p).source→
        let Q := H.Q p (e x)
        F.coframe p (A.chart p x)*actualSpinAnnularDerivative e (A.chart p) (e x)=nativeSpinQMatrix Q*C (e x) ∧
        C (e x)*actualSpinAnnularDerivative (A.chart p) e (A.chart p x)=
          nativeSpinQMatrix (nativeSpinQConj Q)*F.coframe p (A.chart p x) := by
  intro C
  have G (y : SpaceModel) (hy : y∈e.target) : (C y).transpose*C y=h y :=
    (actual_same_metric_oriented_frame_pair s s₂ (h y) (sym y hy) (pos y hy)).2.2.1
  let V : TopologicalSpace.Opens SpaceModel := ⟨e.target,e.open_target⟩
  have cs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>C y i j) e.target := by
    exact actual_native_spin_matrix_product_smooth V (fun _=>actualSpinFrameOrientation s)
      (fun y=>actualSpinCoframe (h y)) (fun _ _=>contDiffOn_const)
      (actual_native_spin_frames_smooth e.target h hs sym pos).1 i j
  obtain ⟨H⟩ := actual_spin_the_whole_original_ADM_annulus_or_compact_crossing_half_has_its_literal_smooth_spin_frame_without_an_angular_subdivision
    F e Jc band base fwd back
  refine ⟨G,cs,H,?_⟩
  intro p x he hp
  have mem (a b : OpenPartialHomeomorph M SpaceModel) (ha : x∈a.source) (hb : x∈b.source) :
      a x∈(actualSpinAnnularChartOverlap a b : Set SpaceModel) := by
    refine ⟨a.map_source ha,?_⟩
    change a.symm (a x)∈b.source
    rwa [a.left_inv ha]
  have hf := mem e (A.chart p) he hp
  have hi := mem (A.chart p) e hp he
  have de := ((fwd p _ hf).contDiffAt ((actualSpinAnnularChartOverlap _ _).isOpen.mem_nhds hf)).differentiableAt (by simp)
  have di := ((back p _ hi).contDiffAt ((actualSpinAnnularChartOverlap _ _).isOpen.mem_nhds hi)).differentiableAt (by simp)
  exact actual_spin_the_actual_annular_spin_comparison_and_its_conjugate_identify_both_real_coframe_changes
    F e H p x he hp (h (e x)) s s₂ (sym _ hf.1) (pos _ hf.1) de di
    ((actual_spin_the_true_annular_coframe_reads_the_exact_pulled_original_metric_instead_of_an_independent_Gram F e p x he hp).trans
      (gram p x he hp).symm) (sign p x he hp)

#print axioms actual_spin_one_true_connected_annular_room_has_a_single_original_handedness_from_its_native_spin_lift
#print axioms actual_spin_the_actual_annular_spin_comparison_and_its_conjugate_identify_both_real_coframe_changes
#print axioms actual_spin_one_given_physical_annular_Gram_and_its_true_sign_make_all_cutoff_smooth_seam_spin_transition_rows
end
end EMClassification.Tod3.SpinObstruction
