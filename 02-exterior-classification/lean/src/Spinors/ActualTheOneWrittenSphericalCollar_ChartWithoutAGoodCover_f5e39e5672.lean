import integration_tod3.SpinActualOneSphericalCollarGluingUsesItsPhysicalSignCoverRatherThanConnectedChartIntersections
import integration_tod3.SpinActualTheCoherentSmoothQuaternionAtEveryTrueStarGivesARealFrameAndFibreCoordinatesOnTheWholeUncutOriginalTail

/-! The collar is one literal spatial coordinate on the old exterior.
Its Gram and its handedness are read from the actual old coframes and
their two true Jacobians. The only covering section is on the whole
spherical band; each written old-chart intersection can be arbitrary.
The coherent quaternion lift is smooth in the same collar coordinate. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_written_spherical_band_of_any_native_spin_lift_has_coherent_smooth_comparisons_on_all_original_overlaps
    (F : ActualC30RMarkedSpinLift A) (e : OpenPartialHomeomorph M SpaceModel)
    {J : Set ℝ} (Jc : Convex ℝ J) (band : e.source≃ₜ J×ActualEndUnitSphere) (base : e.source)
    (fwd : ∀ p,ContDiffOn ℝ ∞ (actualSpinAnnularForward e (A.chart p)) (actualSpinAnnularChartOverlap e (A.chart p)))
    (back : ∀ p,ContDiffOn ℝ ∞ (actualSpinAnnularForward (A.chart p) e) (actualSpinAnnularChartOverlap (A.chart p) e)) :
    ∃ Q : M→SpaceModel→NativeSpinQuaternion,
      (∀ p,ContDiffOn ℝ ∞ (fun y=>(Q p y).1) (actualSpinAnnularChartOverlap e (A.chart p))) ∧
      (∀ p i,ContDiffOn ℝ ∞ (fun y=>(Q p y).2 i) (actualSpinAnnularChartOverlap e (A.chart p))) ∧
      (∀ p x,x∈e.source→x∈(A.chart p).source→nativeSpinQNorm (Q p (e x))=1 ∧
        nativeSpinQMatrix (Q p (e x))=
          actualSpinOrientedAnnularNormalize (actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift e p (e x))) ∧
      ∀ p q x,x∈e.source→x∈(A.chart p).source→x∈(A.chart q).source→
        nativeSpinQProduct (F.lift p q x) (Q p (e x))=Q q (e x) := by
  classical
  let U (p : M) := actualSpinAnnularChartOverlap e (A.chart p)
  let T (p : M) := actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift e p
  let R (p : M) (y : SpaceModel) := actualSpinOrientedAnnularNormalize (T p y)
  have mem (a b : OpenPartialHomeomorph M SpaceModel) (x : M) (ha : x∈a.source) (hb : x∈b.source) :
      a x∈(actualSpinAnnularChartOverlap a b : Set SpaceModel) := by
    refine ⟨a.map_source ha,?_⟩
    change a.symm (a x)∈b.source
    rwa [a.left_inv ha]
  have deriv (p : M) (x : M) (hx : x∈e.source) (hp : x∈(A.chart p).source) :
      DifferentiableAt ℝ (actualSpinAnnularForward e (A.chart p)) (e x) :=
    ((fwd p _ (mem _ _ x hx hp)).contDiffAt ((U p).isOpen.mem_nhds (mem _ _ x hx hp))).differentiableAt (by simp)
  have invD (p : M) (x : M) (hx : x∈e.source) (hp : x∈(A.chart p).source) :
      DifferentiableAt ℝ (actualSpinAnnularForward (A.chart p) e) (A.chart p x) :=
    ((back p _ (mem _ _ x hp hx)).contDiffAt ((actualSpinAnnularChartOverlap _ _).isOpen.mem_nhds
      (mem _ _ x hp hx))).differentiableAt (by simp)
  have reg (p : M) (y : SpaceModel) (hy : y∈(U p : Set SpaceModel)) : IsUnit (T p y).det := by
    let x := e.symm y
    have hx : x∈e.source := e.map_target hy.1
    have hp : x∈(A.chart p).source := hy.2
    have eq : e x=y := e.right_inv hy.1
    have d := congrArg Matrix.det (actual_spin_the_two_real_annular_reading_directions_have_mutually_inverse_jacobians
      e (A.chart p) x hx hp (deriv p x hx hp) (invD p x hx hp)).2
    rw [Matrix.det_mul,Matrix.det_one,eq] at d
    have j : IsUnit (actualSpinAnnularDerivative e (A.chart p) y).det := by
      apply isUnit_iff_ne_zero.mpr
      intro z
      rw [z,zero_mul] at d
      exact zero_ne_one d
    change IsUnit (F.coframe p (A.chart p x)*actualSpinAnnularDerivative e (A.chart p) y).det
    rw [Matrix.det_mul]
    exact (F.asPhysicalPrelift.actual_coframe_rank p _ ((A.chart p).map_source hp)).mul j
  have Tr (p : M) (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>T p y i j) (U p) := by
    apply actual_native_spin_matrix_product_smooth _ _ _ _ _ i j
    · intro a b
      apply (F.coframeSmooth p a b).comp (fwd p)
      exact fun _ hy=>(A.chart p).map_source hy.2
    · exact actual_spin_the_real_annular_derivative_is_smooth_on_its_entire_true_native_domain e (A.chart p) (fwd p)
  have Rr (p : M) (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>R p y i j) (U p) :=
    actual_spin_the_oriented_annular_normalization_is_smooth_at_every_invertible_physical_read (U p) (T p) (Tr p) (reg p) i j
  have SR (p : M) (y : SpaceModel) (hy : y∈(U p : Set SpaceModel)) :
      (R p y).transpose*R p y=1 ∧ (R p y).det=1 :=
    actual_spin_the_true_annular_matrix_normalization_is_a_proper_orthogonal_matrix _ (reg p y hy)
  let Y := e.target
  let x (y : Y) : M := e.symm y.val
  let V (p : M) : Set Y := x ⁻¹' (A.chart p).source
  let K (p q : M) (y : SpaceModel) := F.lift p q (e.symm y)
  let P (p q : M) (y : Y) := K p q y.val
  have xc : Continuous x := continuous_subtype_val.comp e.toHomeomorphSourceTarget.symm.continuous
  have vo (p : M) : IsOpen (V p) := (A.chart p).open_source.preimage xc
  have next (p q : M) (y : SpaceModel) (yp : y∈(U p : Set SpaceModel)) (yq : y∈(U q : Set SpaceModel)) :
      ContDiffAt ℝ ∞ (fun z=>(K p q z).1) y ∧ ∀ i,ContDiffAt ℝ ∞ (fun z=>(K p q z).2 i) y := by
    let f := actualSpinAnnularForward e (A.chart p)
    have d : ContDiffAt ℝ ∞ f y := (fwd p _ yp).contDiffAt ((U p).isOpen.mem_nhds yp)
    have inQ : f y∈(A.spinOverlap p q : Set SpaceModel) := by
      refine ⟨(A.chart p).map_source yp.2,?_⟩
      change (A.chart p).symm ((A.chart p) (e.symm y))∈(A.chart q).source
      rw [(A.chart p).left_inv yp.2]
      exact yq.2
    have E : K p q=ᶠ[𝓝 y] fun z=>F.lift p q ((A.chart p).symm (f z)) := by
      filter_upwards [(U p).isOpen.eventually_mem yp] with z hz
      change F.lift p q (e.symm z)=F.lift p q ((A.chart p).symm ((A.chart p) (e.symm z)))
      rw [(A.chart p).left_inv hz.2]
    have n := (A.spinOverlap p q).isOpen.mem_nhds inQ
    refine ⟨(((F.smoothScalar p q _ inQ).contDiffAt n).comp y d).congr_of_eventuallyEq
      (E.mono (fun z h=>congrArg Prod.fst h)),?_⟩
    intro i
    exact (((F.smoothVector p q i _ inQ).contDiffAt n).comp y d).congr_of_eventuallyEq
      (E.mono (fun z h=>congrArg (fun v : NativeSpinQuaternion=>v.2 i) h))
  have pc (p q : M) (y : Y) (yp : y∈V p) (yq : y∈V q) : ContinuousAt (P p q) y := by
    obtain ⟨a,b⟩ := next p q y.val ⟨y.property,yp⟩ ⟨y.property,yq⟩
    exact (a.continuousAt.prodMk (continuousAt_pi.mpr (fun i=>(b i).continuousAt))).comp continuous_subtype_val.continuousAt
  have cov (p q : M) (y : Y) (yp : y∈V p) (yq : y∈V q) :
      nativeSpinQMatrix (P p q y)*R p y.val=R q y.val := by
    let m := e.symm y.val
    have me : m∈e.source := e.map_target y.property
    have eq : e m=y.val := e.right_inv y.property
    obtain ⟨l,g,s⟩ := actual_spin_the_independent_annular_chart_has_a_single_metric_gram_and_one_oriented_determinant_on_all_overlapping_stars
      F.asPhysicalPrelift e p q m me yp yq (deriv p m me yp)
    change T q (e m)=nativeSpinQMatrix (P p q y)*T p (e m) at l
    change (T q (e m)).transpose*T q (e m)=(T p (e m)).transpose*T p (e m) at g
    change (T q (e m)).det=(T p (e m)).det at s
    rw [eq] at l g s
    exact (actual_spin_normalization_commutes_with_the_actual_oriented_gauge_of_an_annular_frame _ _ _ l g s).symm
  let pick (a : Y) : M := x a
  have pickIn (a : Y) : a.val∈(U (pick a) : Set SpaceModel) := ⟨a.property,A.memSource (x a)⟩
  choose r rpos rin using (fun a : Y=>Metric.isOpen_iff.mp (U (pick a)).isOpen a.val (pickIn a))
  let B (a : Y) : TopologicalSpace.Opens SpaceModel := ⟨Metric.ball a.val (r a),Metric.isOpen_ball⟩
  let W (a : Y) : Set Y := (Subtype.val : Y→SpaceModel) ⁻¹' (B a : Set SpaceModel)
  have wown (a : Y) : a∈W a := Metric.mem_ball_self (rpos a)
  have wV (a : Y) : W a⊆V (pick a) := fun _ h=>(rin a h).2
  have loc (a : Y) : ∃ l : SpaceModel→NativeSpinQuaternion,
      ContDiffOn ℝ ∞ (fun y=>(l y).1) (B a) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun y=>(l y).2 i) (B a)) ∧
      ∀ y∈(B a : Set SpaceModel),nativeSpinQNorm (l y)=1 ∧ nativeSpinQMatrix (l y)=R (pick a) y := by
    let _ : ContractibleSpace (B a) := (convex_ball a.val (r a)).contractibleSpace ⟨a.val,wown a⟩
    exact actual_spin_SO3_smooth_lift_extends_in_its_real_domain (B a) ⟨a.val,wown a⟩ (R (pick a))
      (fun i j=>(Rr (pick a) i j).mono (rin a)) (fun y hy=>SR (pick a) y (rin a hy))
  choose l l₀ l₁ lr using loc
  have lC (a b : Y) (hb : b∈W a) : ContinuousAt (fun y : Y=>l a y.val) b := by
    have n := (B a).isOpen.mem_nhds hb
    exact (((l₀ a b.val hb).contDiffAt n).continuousAt.prodMk
      (continuousAt_pi.mpr (fun i=>((l₁ a i b.val hb).contDiffAt n).continuousAt))).comp continuous_subtype_val.continuousAt
  let physical : Y≃ₜ J×ActualEndUnitSphere := e.toHomeomorphSourceTarget.symm.trans band
  obtain ⟨q,qr,ql,qg⟩ :=
    actual_spin_one_true_spherical_collar_compares_all_its_old_spin_frames_to_the_same_reference_without_any_connected_pair_hypothesis
      Jc physical (e.toHomeomorphSourceTarget base) V vo P (fun p y=>R p y.val)
      (fun p q y h k=>F.unit p q (x y) h k) (fun p y h=>F.identity p (x y) h)
      (fun p q r y h k m=>F.cocycle p q r (x y) h k m) pc cov pick W
      (fun a=>(B a).isOpen.preimage continuous_subtype_val) wown wV (fun a y=>l a y.val) lC
      (fun a y h=>lr a y.val h)
  let Q (p : M) (y : SpaceModel) : NativeSpinQuaternion := if h : y∈e.target then q p ⟨y,h⟩ else actualSpinQOne
  have reads (p : M) (y : Y) : Q p y.val=q p y := dite_eq_left y.property
  have smooth (p : M) (y : SpaceModel) (hy : y∈(U p : Set SpaceModel)) :
      ContDiffAt ℝ ∞ (fun z=>(Q p z).1) y ∧ ∀ i,ContDiffAt ℝ ∞ (fun z=>(Q p z).2 i) y := by
    let a : Y := ⟨y,hy.1⟩
    obtain ⟨s,hs⟩ := qg p a a (wown a) hy.2
    let H (z : SpaceModel) := nativeSpinQProduct (K (pick a) p z) (l a z)
    have E : Q p=ᶠ[𝓝 y] fun z=>actualSpinLiftSign s (H z) := by
      have N : Filter.map (Subtype.val : Y→SpaceModel) (𝓝 a)=𝓝 y :=
        e.open_target.isOpenEmbedding_subtypeVal.map_nhds_eq a
      rw [←N]
      change ∀ᶠ z : Y in 𝓝 a,Q p z.val=actualSpinLiftSign s (H z.val)
      filter_upwards [hs] with z hz
      exact (reads p z).trans hz
    have L := next (pick a) p y (pickIn a) hy
    have M := actual_spin_quaternion_product_of_two_smooth_fields_at (K (pick a) p) (l a) y L.1 L.2
      ((l₀ a y (wown a)).contDiffAt ((B a).isOpen.mem_nhds (wown a)))
      (fun i=>(l₁ a i y (wown a)).contDiffAt ((B a).isOpen.mem_nhds (wown a)))
    by_cases h : s=0
    · have g : Q p=ᶠ[𝓝 y] H := by simpa only [actualSpinLiftSign,ite_eq_left h] using E
      exact ⟨M.1.congr_of_eventuallyEq (g.fun_comp Prod.fst),
        fun i=>(M.2 i).congr_of_eventuallyEq (g.fun_comp (fun b=>b.2 i))⟩
    · have g : Q p=ᶠ[𝓝 y] fun z=> -(H z) := by simpa only [actualSpinLiftSign,ite_eq_right h] using E
      exact ⟨M.1.neg.congr_of_eventuallyEq (g.fun_comp Prod.fst),
        fun i=>(M.2 i).neg.congr_of_eventuallyEq (g.fun_comp (fun b=>b.2 i))⟩
  refine ⟨Q,fun p y h=>(smooth p y h).1.contDiffWithinAt,
    fun p i y h=>((smooth p y h).2 i).contDiffWithinAt,?_,?_⟩
  · intro p m hm hp
    let a : Y := ⟨e m,e.map_source hm⟩
    have ap : a∈V p := by change e.symm (e m)∈(A.chart p).source; rwa [e.left_inv hm]
    change nativeSpinQNorm (Q p a.val)=1 ∧ nativeSpinQMatrix (Q p a.val)=R p a.val
    rw [reads p a]
    exact qr p a ap
  · intro p r m hm hp hr
    let a : Y := ⟨e m,e.map_source hm⟩
    have ap : a∈V p := by change e.symm (e m)∈(A.chart p).source; rwa [e.left_inv hm]
    have ar : a∈V r := by change e.symm (e m)∈(A.chart r).source; rwa [e.left_inv hm]
    have eq := ql p r a ap ar
    change nativeSpinQProduct (F.lift p r (e.symm (e m))) (q p a)=q r a at eq
    rw [e.left_inv hm,←reads p a,←reads r a] at eq
    exact eq

theorem actual_spin_the_whole_original_ADM_annulus_or_compact_crossing_half_has_its_literal_smooth_spin_frame_without_an_angular_subdivision
    (F : ActualC30RMarkedSpinLift A) (e : OpenPartialHomeomorph M SpaceModel)
    {J : Set ℝ} (Jc : Convex ℝ J) (band : e.source≃ₜ J×ActualEndUnitSphere) (base : e.source)
    (fwd : ∀ p,ContDiffOn ℝ ∞ (actualSpinAnnularForward e (A.chart p)) (actualSpinAnnularChartOverlap e (A.chart p)))
    (back : ∀ p,ContDiffOn ℝ ∞ (actualSpinAnnularForward (A.chart p) e) (actualSpinAnnularChartOverlap (A.chart p) e)) :
    Nonempty (ActualGenuineWholeTailSpinFrame F e) := by
  obtain ⟨Q,s,v,T,c⟩ :=
    actual_spin_the_written_spherical_band_of_any_native_spin_lift_has_coherent_smooth_comparisons_on_all_original_overlaps
      F e Jc band base fwd back
  exact ⟨⟨Q,s,v,(fun p x he hp=>(T p x he hp).1),(fun p x he hp=>(T p x he hp).2),c⟩⟩

#print axioms actual_spin_the_written_spherical_band_of_any_native_spin_lift_has_coherent_smooth_comparisons_on_all_original_overlaps
#print axioms actual_spin_the_whole_original_ADM_annulus_or_compact_crossing_half_has_its_literal_smooth_spin_frame_without_an_angular_subdivision
end
end EMClassification.Tod3.SpinObstruction
