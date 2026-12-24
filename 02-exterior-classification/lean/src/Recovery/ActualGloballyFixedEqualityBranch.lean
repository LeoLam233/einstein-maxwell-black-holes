import integration_tod3.SpinActualOpenHalfMeasure
import integration_tod3.RecoveryActualEqualityScalarFromSameDefects
import integration_tod3.SpinActualRelativeCycleFromTrueCover

/-! The actual lapse and second real potential yield a *single*
invariant p²−N² on the original connected interior. An inner N→0
and one positive far-end p choose the original u chartwise without
choosing a sign or integration constant on each comparison chart. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford SpinObstruction PairedGeometry Metric
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14500000

theorem actual_written_zero_derivative_is_one_constant_on_connected_original_side
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (W : Set M) (Wo : IsOpen W) (Wp : IsPreconnected W) (f : M→ℝ)
    (fd : ∀ p y,y∈A.halfWrittenTarget W p→
      HasFDerivAt (f ∘ (A.chart p).symm) (0 : SpaceModel→L[ℝ]ℝ) y) :
    ∀ x∈W,∀ z∈W,f x=f z := by
  let _ : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp Wp
  let g : W→ℝ := f ∘ Subtype.val
  have L : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let p := x.val
    let e := A.chart p
    let a := e p
    let V := A.halfWrittenTarget W p
    have aV : a∈V := ⟨e.map_source (A.memSource p),by
      change e.symm (e p)∈W
      rw [e.left_inv (A.memSource p)]
      exact x.property⟩
    obtain ⟨r,r0,br⟩ := Metric.isOpen_iff.mp (A.halfWrittenTarget_open W Wo p) a aV
    let B := Metric.ball a r
    let u := f ∘ e.symm
    have H (y : SpaceModel) (hy : y∈B) : HasFDerivAt u (0 : SpaceModel→L[ℝ]ℝ) y := fd p y (br hy)
    have bd (y : SpaceModel) (hy : y∈B) : ‖fderiv ℝ u y-(0 : SpaceModel→L[ℝ]ℝ)‖≤0 := by
      rw [(H y hy).fderiv,sub_zero,norm_zero]
    have e0 (y : SpaceModel) (hy : y∈B) : u y=u a := by
      have D := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le'
        (fun y hy=>(H y hy).differentiableAt) bd (Metric.mem_ball_self r0) hy
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using D) (norm_nonneg _)))
    let U := e.source∩e ⁻¹' B
    have Uo : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have pU : p∈U := ⟨A.memSource p,Metric.mem_ball_self r0⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually (Uo.mem_nhds pU)] with z hz
    have zz : z.val∈U := hz
    have D := e0 (e z.val) zz.2
    change f (e.symm (e z.val))=f (e.symm (e p)) at D
    rw [e.left_inv zz.1,e.left_inv (A.memSource p)] at D
    exact D
  intro x hx z hz
  exact L.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨z,hz⟩

theorem actual_fixed_equality_branch_is_nonnegative_and_positive_p
    {M : Type*} [TopologicalSpace M] (W : Set M) (Wp : IsPreconnected W)
    (p n : M→ℝ) (pC : ContinuousOn p W) (n0 : ∀ x∈W,0<n x)
    (z : M) (hz : z∈W) (pz : 0<p z)
    (inv : ∀ x∈W,p x^2-n x^2=p z^2-n z^2)
    (a : ℕ→M) (aw : ∀ k,a k∈W) (inner : Tendsto (n ∘ a) atTop (𝓝 0)) :
    ∃ d : ℝ,0≤d ∧ ∀ x∈W,p x^2-n x^2=d^2 ∧ 0<p x ∧ 0<p x+n x := by
  let C := p z^2-n z^2
  have C0 : 0≤C := by
    have O : Tendsto (fun k=>n (a k)^2) atTop (𝓝 (0:ℝ)) := by simpa using inner.pow 2
    have K : -C≤0 := le_of_tendsto_of_tendsto' tendsto_const_nhds O (fun k=>by
      have Z := inv (a k) (aw k)
      change p (a k)^2-n (a k)^2=C at Z
      linarith only [Z,sq_nonneg (p (a k))])
    exact neg_nonpos.mp K
  have np (x : M) (hx : x∈W) : p x≠0 := by
    intro h
    have Z := inv x hx
    change p x^2-n x^2=C at Z
    rw [h,zero_pow (by decide),zero_sub] at Z
    linarith only [Z,sq_pos_of_pos (n0 x hx),C0]
  have P (x : M) (hx : x∈W) : 0<p x := by
    by_contra! b
    have OC : (p '' W).OrdConnected := (Wp.image p pC).ordConnected
    have Z : (0:ℝ)∈p '' W := OC.out ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ ⟨b,pz.le⟩
    obtain ⟨y,hy,ey⟩ := Z
    exact np y hy ey
  let d := Real.sqrt C
  refine ⟨d,Real.sqrt_nonneg _,fun x hx=>⟨(inv x hx).trans (Real.sq_sqrt C0).symm,P x hx,?_⟩⟩
  exact add_pos (P x hx) (n0 x hx)

theorem actual_original_equality_differentials_choose_global_positive_log_branch
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (W : Set M) (Wo : IsOpen W) (Wp : IsPreconnected W)
    (p n : M→ℝ) (pC : ContinuousOn p W) (n0 : ∀ x∈W,0<n x)
    (z : M) (hz : z∈W) (pz : 0<p z)
    (a : ℕ→M) (aw : ∀ k,a k∈W) (inner : Tendsto (n ∘ a) atTop (𝓝 0))
    (E : M→SpaceModel→Tangent)
    (pd : ∀ q y,y∈A.halfWrittenTarget W q→DifferentiableAt ℝ (p ∘ (A.chart q).symm) y)
    (nd : ∀ q y,y∈A.halfWrittenTarget W q→DifferentiableAt ℝ (n ∘ (A.chart q).symm) y)
    (dp : ∀ q y,y∈A.halfWrittenTarget W q→actualNativeFrameD (A.metric q) (p ∘ (A.chart q).symm) y=
      n ((A.chart q).symm y) • E q y)
    (dn : ∀ q y,y∈A.halfWrittenTarget W q→actualNativeFrameD (A.metric q) (n ∘ (A.chart q).symm) y=
      p ((A.chart q).symm y) • E q y)
    (sy : ∀ q y,y∈A.halfWrittenTarget W q→∀ i j,A.metric q y i j=A.metric q y j i)
    (po : ∀ q y,y∈A.halfWrittenTarget W q→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q y) v) :
    ∃ d : ℝ,0≤d ∧ (∀ x∈W,p x^2-n x^2=d^2 ∧ 0<p x ∧ 0<p x+n x) ∧
      ∀ q y,y∈A.halfWrittenTarget W q→
        actualNativeFrameD (A.metric q) ((fun x=>Real.log (p x+n x)) ∘ (A.chart q).symm) y=E q y := by
  let f := fun x=>p x^2-n x^2
  have F (q : M) (y : SpaceModel) (hy : y∈A.halfWrittenTarget W q) :
      HasFDerivAt (f ∘ (A.chart q).symm) (0 : SpaceModel→L[ℝ]ℝ) y := by
    have D := actual_native_equality_constant_mass_difference_differential (A.metric q)
      (p ∘ (A.chart q).symm) (n ∘ (A.chart q).symm) y (E q y)
      (pd q y hy) (nd q y hy) (dp q y hy) (dn q y hy) (sy q y hy) (po q y hy)
    have C : DifferentiableAt ℝ (f ∘ (A.chart q).symm) y :=
      ((pd q y hy).pow 2).sub ((nd q y hy).pow 2)
    rw [←D]
    exact C.hasFDerivAt
  have inv := actual_written_zero_derivative_is_one_constant_on_connected_original_side A W Wo Wp f F
  obtain ⟨d,d0,D⟩ := actual_fixed_equality_branch_is_nonnegative_and_positive_p W Wp p n pC n0 z hz pz
    (fun x hx=>inv x hx z hz) a aw inner
  refine ⟨d,d0,D,fun q y hy=>?_⟩
  exact actual_native_equality_produces_same_log_electric (A.metric q)
    (p ∘ (A.chart q).symm) (n ∘ (A.chart q).symm) y (E q y) (pd q y hy) (nd q y hy)
    (dp q y hy) (dn q y hy) (D ((A.chart q).symm y) hy.2).2.2

#print axioms actual_written_zero_derivative_is_one_constant_on_connected_original_side
#print axioms actual_fixed_equality_branch_is_nonnegative_and_positive_p
#print axioms actual_original_equality_differentials_choose_global_positive_log_branch
end
end EMClassification.Tod3.Recovery