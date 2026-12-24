import _native_ldh_flux_15.C30RSeatFluxActualWholeCoordinateSphereTests
import integration_tod3.SpinActualPhysicalTransitionChain
import TOD2_FORWARD_KN_ACTUAL_THE_POSITIVE_HODGE_SPATIAL_RELABELING_IS_A_TRUE_SMOOTH_ORBIT_CHART_WHOSE_ZERO_SECTION_CLOCK_AND_ALL_FOUR_RAW_PRODUCT_COORDINATES_ARE_THE_PHYSICAL_REFLECTION_M87

/-! The original normalized harmonic observer and a physically positive
native Gauss chart may differ by an axis reflection. Keep the original
radius and measure in the harmonic observer; transfer the two actual
vector fields and the metric through the same genuine coordinate map.
Nothing in the switch or the outward conormal assumes that the transition
preserves Hodge handedness. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix MeasureTheory Metric Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry Recovery ChartCovariance
open EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
variable {t R:M→ℝ} {E Z:RestActualSpatialDivergenceField A}

theorem the_true_original_harmonic_and_Hodge_positive_charts_share_one_observer_through_their_actual_spatial_axis_change
    (k:OpenPartialHomeomorph M SpaceModel) (a:M)
    (same:A.chart a=k ∨ A.chart a=knActualReflectedPhysicalOrbitChart k) :
    ∃ L:SpaceModel≃L[ℝ]SpaceModel,k.source⊆(A.chart a).source ∧
      ∀q∈k.source,A.chart a q=L (k q) := by
  rcases same with h|h
  · exact ⟨ContinuousLinearEquiv.refl ℝ SpaceModel,by rw [h],fun q _=>congrArg (fun e:OpenPartialHomeomorph M SpaceModel=>e q) h⟩
  · refine ⟨knActualSpatialDomainSignFlip,?_,?_⟩
    · intro q hq
      rw [h]
      change q∈k.source ∧ k q∈(univ:Set SpaceModel)
      exact ⟨hq,mem_univ _⟩
    · intro q _
      rw [h]
      rfl

private theorem c30r_original_observer_transfer_det_ne_zero (L:SpaceModel≃L[ℝ]SpaceModel):
    (actualSpatialTransferMatrix L.toContinuousLinearMap).det≠0 := by
  have h:L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap=ContinuousLinearMap.id ℝ SpaceModel:=by
    apply ContinuousLinearMap.ext
    intro v
    exact L.apply_symm_apply v
  have i:actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1:=by
    ext a b
    rw [actual_spatial_transfer_axis]
    simp [endUnitAxis,Matrix.one_apply,eq_comm]
  have m:actualSpatialTransferMatrix L.toContinuousLinearMap*actualSpatialTransferMatrix L.symm.toContinuousLinearMap=1:=by
    rw [←actual_spatial_transfer_comp,h,i]
  intro bad
  have q:=congrArg Matrix.det m
  rw [Matrix.det_mul,bad,zero_mul,Matrix.det_one] at q
  exact zero_ne_one q

theorem the_same_actual_Gauss_current_and_metric_read_in_the_literal_original_harmonic_observer_regardless_of_its_Hodge_hand
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (k:OpenPartialHomeomorph M SpaceModel) (a:M) (L:SpaceModel≃L[ℝ]SpaceModel)
    (source:k.source⊆(A.chart a).source) (read:∀q∈k.source,A.chart a q=L (k q))
    (y:SpaceModel) (hy:y∈k.target)
    (hs:∀p z,z∈(A.chart p).target→∀i j,A.metric p z i j=A.metric p z j i)
    (hp:∀p z,z∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v) :
    let q:=k.symm y
    let g:=originalSelectedHarmonicMetric A k y
    let B:=actualSpatialTransferMatrix L.toContinuousLinearMap
    let U:=originalSelectedHarmonicTriad A k y
    let e:V3:=(L.symm (E.vector a (L y))).ofLp
    let z:V3:=(L.symm (Z.vector a (L y))).ofLp
    g=B.transpose*A.metric a (L y)*B ∧ (∀i j,g i j=g j i) ∧
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic g v) ∧ U.transpose*U=1 ∧
    ∀v w:ℝ,U.transpose *ᵥ testCurrent (G.S q) (G.fE q) (G.X q) (G.b q) v w=
      actualSpinCoframe g *ᵥ ((2*max (v^2-w^2) (t q*(v^2+w^2))) • e-(v^2+w^2) • z) := by
  intro q g B U e z
  let c:=A.chart a
  let b:=A.chart q
  let h:=A.metric q (b q)
  let J:=originalSelectedHarmonicJacobian A k y
  let D:=actualSpatialTransferMatrix (fderiv ℝ (A.transition a q) (L y))
  let s₀:=A.metric a (L y)
  have qk:q∈k.source:=k.map_target hy
  have qa:q∈c.source:=source qk
  have qb:q∈b.source:=A.memSource q
  have qx:c q=L y:=by
    change A.chart a q=L y
    rw [read q qk,k.right_inv hy]
  have tx:L y∈c.target:=qx ▸ c.map_source qa
  have tb:b q∈b.target:=b.map_source qb
  have tg : (fun x => b (k.symm x)) =ᶠ[𝓝 y]
      ((A.transition a q) ∘ (L : SpaceModel → SpaceModel)) := by
    filter_upwards [k.open_target.eventually_mem hy] with x hx
    have xs:=k.map_target hx
    have s:(A.chart a) (k.symm x)=L x:=by rw [read _ xs,k.right_inv hx]
    change b (k.symm x)=b (c.symm (L x))
    rw [←s,c.left_inv (source xs)]
  have pd:DifferentiableAt ℝ (A.transition a q) (L y):=
    qx ▸ A.transitionDiff a q q ⟨qa,qb⟩
  have dt:fderiv ℝ (fun x=>b (k.symm x)) y=
      (fderiv ℝ (A.transition a q) (L y)).comp L.toContinuousLinearMap:=
    tg.fderiv_eq.trans (pd.hasFDerivAt.comp y L.toContinuousLinearMap.hasFDerivAt).fderiv
  have Jb:J=D*B:=by
    change actualSpatialTransferMatrix (fderiv ℝ (fun x=>b (k.symm x)) y)=_
    rw [dt,actual_spatial_transfer_comp]
  have mid:s₀=D.transpose*h*D:=by
    have v:=A.metricTransition a q q ⟨qa,qb⟩
    rw [qx] at v
    change s₀=actualNativeSpatialMetricPull (A.metric q) (A.transition a q) (L y) at v
    have place : A.transition a q (L y)=b q := by
      change b (c.symm (L y))=b q
      rw [←qx,c.left_inv qa]
    unfold actualNativeSpatialMetricPull at v
    rw [place] at v
    exact v
  have raw:g=B.transpose*s₀*B:=by
    change J.transpose*h*J=_
    rw [Jb,mid,Matrix.transpose_mul]
    noncomm_ring
  obtain ⟨gs,gp⟩:=true_positive_spatial_gram_pulls_across_each_actual_nonsingular_chart s₀ B (hs a _ tx) (hp a _ tx)
    (c30r_original_observer_transfer_det_ne_zero L)
  rw [←raw] at gs gp
  have same:g=J.transpose*h*J:=rfl
  obtain ⟨orth,_,_⟩:=each_actual_unsigned_metric_transition_gives_its_canonical_two_sided_isometric_triad h g J (hs q _ tb) (hp q _ tb) gs gp same
  change U.transpose*U=1 at orth
  have carry (W:RestActualSpatialDivergenceField A):
      J *ᵥ (L.symm (W.vector a (L y))).ofLp=(W.vector q (b q)).ofLp := by
    rw [Jb,←Matrix.mulVec_mulVec]
    have cancel:B *ᵥ (L.symm (W.vector a (L y))).ofLp=(W.vector a (L y)).ofLp:=by
      rw [show B *ᵥ (L.symm (W.vector a (L y))).ofLp=(L (L.symm (W.vector a (L y)))).ofLp from
        actual_spatial_transfer_vector L.toContinuousLinearMap _,L.apply_symm_apply]
    rw [cancel]
    have v:=W.changes a q q ⟨qa,qb⟩
    rw [qx] at v
    exact (actual_spatial_transfer_vector (fderiv ℝ (A.transition a q) (L y)) (W.vector a (L y))).trans
      (congrArg (fun s:SpaceModel=>s.ofLp) v)
  let F:=actualSpinFrame g
  let C:=actualSpinCoframe g
  have dual:F*C=1:=(actual_spin_coframe_dual_exact g gs gp).2
  have old:actualSpinCoframe h*actualSpinFrame h=1:=(actual_spin_coframe_dual_exact h (hs q _ tb) (hp q _ tb)).1
  have obs (W:RestActualSpatialDivergenceField A) (x:V3) (own:(W.vector q (b q)).ofLp=actualSpinFrame h *ᵥ x):
      U.transpose *ᵥ x=C *ᵥ (L.symm (W.vector a (L y))).ofLp := by
    have v:U *ᵥ (C *ᵥ (L.symm (W.vector a (L y))).ofLp)=x:=calc
      _=((actualSpinCoframe h*J*F)*C) *ᵥ (L.symm (W.vector a (L y))).ofLp:=by rw [Matrix.mulVec_mulVec];rfl
      _=actualSpinCoframe h *ᵥ (J *ᵥ (L.symm (W.vector a (L y))).ofLp):=by
        rw [Matrix.mul_assoc (actualSpinCoframe h*J),dual,Matrix.mul_one,←Matrix.mulVec_mulVec]
      _=x:=by rw [carry W,own,Matrix.mulVec_mulVec,old,Matrix.one_mulVec]
    rw [←v,Matrix.mulVec_mulVec,orth,Matrix.one_mulVec]
  have ec:=obs E (EStar (G.S q) (G.fE q) (G.b q)) (G.electric q)
  have zc:=obs Z (cross3 (G.X q) (G.S q).c) (G.rotation q)
  refine ⟨raw,gs,gp,orth,fun v w=>?_⟩
  simp only [testCurrent,Matrix.mulVec_sub,Matrix.mulVec_smul,ec,zc,←G.threshold q,e,z,C]

def actualC30RLiteralOriginalSphereGaussNormal (A:ActualSpatialMetricAtlas M)
    (k:OpenPartialHomeomorph M SpaceModel) (r:ℝ) (directionMark:GraphUnitSphere):V3:=
  let y:=r • directionMark.val
  originalSelectedHarmonicTriad A k y *ᵥ actualC30RNativeSphereOutwardUnitFrame (originalSelectedHarmonicMetric A k y) directionMark.val.ofLp

theorem the_literal_original_coordinate_sphere_needs_no_Hodge_hand_to_measure_its_true_Gauss_outgoing_density
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (k:OpenPartialHomeomorph M SpaceModel) (a:M)
    (view:A.chart a=k ∨ A.chart a=knActualReflectedPhysicalOrbitChart k) (r:ℝ) (ell:SpaceModel→ℝ)
    (v w:GraphUnitSphere→ℝ) (vc:Continuous v) (wc:Continuous w)
    (inside:∀directionMark:GraphUnitSphere,r • directionMark.val∈k.target)
    (hs:∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (hp:∀p y,y∈(A.chart p).target→∀u:Tangent,u≠0→0<spinPhysicalQuadratic (A.metric p y) u)
    (ts:restActualSpatialWrittenSmooth A t) (ls:ContDiffOn ℝ ∞ ell k.target) :
    let y:=fun directionMark:GraphUnitSphere=>r • directionMark.val
    let q:=fun directionMark=>k.symm (y directionMark)
    let g:=originalSelectedHarmonicMetric A k
    let U:=fun directionMark=>originalSelectedHarmonicTriad A k (y directionMark)
    let n:=actualC30RLiteralOriginalSphereGaussNormal A k r
    let err:=fun directionMark=>dot3 (n directionMark) (testCurrent (G.S (q directionMark)) (G.fE (q directionMark)) (G.X (q directionMark)) (G.b (q directionMark)) (v directionMark) (w directionMark))-
      2*dot3 ((U directionMark).transpose *ᵥ n directionMark) (actualNativeFrameD g ell (y directionMark))
    let area:=fun directionMark=>‖y directionMark‖^2*restMassNativeSphereTangentGramArea (g (y directionMark)) (actualC30RWholeCoordinateSphereFrame directionMark)
    (∀directionMark,sq3 (n directionMark)=1) ∧ Continuous (fun directionMark=>area directionMark*err directionMark) ∧
      AEStronglyMeasurable (fun directionMark=>area directionMark*err directionMark) (volume : Measure SpaceModel).toSphere := by
  intro y q g U n err area
  obtain ⟨L,sub,read⟩:=the_true_original_harmonic_and_Hodge_positive_charts_share_one_observer_through_their_actual_spatial_axis_change k a view
  let B:=actualSpatialTransferMatrix L.toContinuousLinearMap
  let c:=fun directionMark=>2*max ((v directionMark)^2-(w directionMark)^2) (t (q directionMark)*((v directionMark)^2+(w directionMark)^2))
  let e:=fun directionMark=>(L.symm (E.vector a (L (y directionMark)))).ofLp
  let z:=fun directionMark=>(L.symm (Z.vector a (L (y directionMark)))).ofLp
  let d:=fun directionMark=>actualNativeScalarAxisDifferential ell (y directionMark)
  let K:=fun directionMark=>c directionMark • e directionMark-((v directionMark)^2+(w directionMark)^2) • z directionMark-(2:ℝ) • ((g (y directionMark))⁻¹ *ᵥ d directionMark)
  let X:=fun directionMark=>actualSpinCoframe (g (y directionMark)) *ᵥ K directionMark
  let nr:=fun directionMark:GraphUnitSphere=>actualC30RNativeSphereOutwardUnitFrame (g (y directionMark)) directionMark.val.ofLp
  have reg (directionMark:GraphUnitSphere):=the_same_actual_Gauss_current_and_metric_read_in_the_literal_original_harmonic_observer_regardless_of_its_Hodge_hand
    G k a L sub read (y directionMark) (inside directionMark) hs hp
  have sm (directionMark:GraphUnitSphere):∀i j,g (y directionMark) i j=g (y directionMark) j i:=(reg directionMark).2.1
  have po (directionMark:GraphUnitSphere):∀h:Tangent,h≠0→0<spinPhysicalQuadratic (g (y directionMark)) h:=(reg directionMark).2.2.1
  have unit (directionMark:GraphUnitSphere):(U directionMark).transpose*(U directionMark)=1:=(reg directionMark).2.2.2.1
  have rawNormal (directionMark:GraphUnitSphere):n directionMark=U directionMark *ᵥ nr directionMark:=rfl
  have sd (directionMark:GraphUnitSphere):dot3 directionMark.val.ofLp directionMark.val.ofLp=1:=the_original_Euclidean_unit_sphere_angle_has_the_required_three_real_unit_slots directionMark
  have ne (directionMark:GraphUnitSphere):directionMark.val.ofLp≠(0:V3):=by
    intro h
    have q₀:=sd directionMark
    rw [h] at q₀
    simp [dot3] at q₀
  have sn (directionMark:GraphUnitSphere):sq3 (n directionMark)=1:=by
    let h:=A.metric (q directionMark) (A.chart (q directionMark) (q directionMark))
    let J:=originalSelectedHarmonicJacobian A k (y directionMark)
    have mem:A.chart (q directionMark) (q directionMark)∈(A.chart (q directionMark)).target:=(A.chart (q directionMark)).map_source (A.memSource (q directionMark))
    exact (a_true_harmonic_spherical_conormal_transports_to_the_exact_old_Gauss_frame_with_unit_norm_and_the_same_outgoing_value
      h (g (y directionMark)) J (hs _ _ mem) (hp _ _ mem) (sm directionMark) (po directionMark) rfl directionMark.val.ofLp (sd directionMark) r).1
  have value (directionMark:GraphUnitSphere):err directionMark=dot3 (nr directionMark) (X directionMark):=by
    have corr:= (reg directionMark).2.2.2.2 (v directionMark) (w directionMark)
    have grad:=the_fixed_original_native_metric_reads_its_true_gradient_in_the_same_physical_frame g (y directionMark) ell (sm directionMark) (po directionMark)
    change dot3 (n directionMark) _-2*dot3 ((U directionMark).transpose *ᵥ n directionMark) (actualNativeFrameD g ell (y directionMark))=_
    rw [rawNormal,dot_on_transposed_legs,corr,Matrix.mulVec_mulVec,unit,Matrix.one_mulVec,grad]
    simp only [X,K,Matrix.mulVec_sub,Matrix.mulVec_smul]
    simp [c,e,z,d,dot3,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul] <;> ring
  have cy:Continuous y:=by
    let c : GraphUnitSphere → ℝ := fun _ => r
    have cc : Continuous c := continuous_const
    have ii : Continuous (fun d : GraphUnitSphere => (d:SpaceModel)) := continuous_subtype_val
    change Continuous (c • (fun d : GraphUnitSphere => (d:SpaceModel)))
    exact cc.smul ii
  have cY:Continuous (fun directionMark=>L (y directionMark)):=L.continuous.comp cy
  have regQ (directionMark:GraphUnitSphere):A.chart a (q directionMark)=L (y directionMark):=by
    rw [read _ (k.map_target (inside directionMark)),k.right_inv (inside directionMark)]
  have tx (directionMark:GraphUnitSphere):L (y directionMark)∈(A.chart a).target:=
    regQ directionMark ▸ (A.chart a).map_source (sub (k.map_target (inside directionMark)))
  have gh:Continuous (fun directionMark=>A.metric a (L (y directionMark))):=continuous_pi fun i=>continuous_pi fun j=>continuousOn_univ.mp
    ((A.metricSmooth a i j).continuousOn.comp cY.continuousOn (fun directionMark _=>tx directionMark))
  have gC:Continuous (fun directionMark=>g (y directionMark)):=by
    have rwg:(fun directionMark=>g (y directionMark))=fun directionMark=>B.transpose*A.metric a (L (y directionMark))*B:=funext (fun directionMark=>(reg directionMark).1)
    rw [rwg]
    exact (continuous_const.mul gh).mul continuous_const
  have ec0:Continuous (fun directionMark=>L.symm (E.vector a (L (y directionMark)))):=L.symm.continuous.comp (continuousOn_univ.mp
    ((E.smooth a).continuousOn.comp cY.continuousOn (fun directionMark _=>tx directionMark)))
  have zc0:Continuous (fun directionMark=>L.symm (Z.vector a (L (y directionMark)))):=L.symm.continuous.comp (continuousOn_univ.mp
    ((Z.smooth a).continuousOn.comp cY.continuousOn (fun directionMark _=>tx directionMark)))
  have ec(i:Ix3):Continuous (fun directionMark=>e directionMark i):=(PiLp.continuous_apply 2 (fun _ :Ix3=>ℝ) i).comp ec0
  have zc(i:Ix3):Continuous (fun directionMark=>z directionMark i):=(PiLp.continuous_apply 2 (fun _ :Ix3=>ℝ) i).comp zc0
  have tc:Continuous (fun directionMark=>t (q directionMark)):=by
    have r:(fun directionMark=>t (q directionMark))=fun directionMark=>t ((A.chart a).symm (L (y directionMark))):=funext fun directionMark=>by
      rw [←regQ directionMark,(A.chart a).left_inv (sub (k.map_target (inside directionMark)))]
    rw [r]
    exact continuousOn_univ.mp ((ts a).continuousOn.comp cY.continuousOn (fun directionMark _=>tx directionMark))
  have dc(i:Ix3):Continuous (fun directionMark=>d directionMark i):=continuousOn_univ.mp
    ((SpatialChartCovariance.actual_normCutSpatialPartial_smoothCoefficients ell k.target k.open_target ls i).continuousOn.comp cy.continuousOn (fun directionMark _=>inside directionMark))
  have iv:Continuous (fun directionMark=>(g (y directionMark))⁻¹):=continuous_iff_continuousAt.mpr fun directionMark=>by
    have h:(g (y directionMark)).det≠0:=isUnit_iff_ne_zero.mp (actual_native_spin_h_det_unit _ (sm directionMark) (po directionMark))
    have hc:ContinuousAt Ring.inverse (g (y directionMark)).det:=by
      rw [show (Ring.inverse:ℝ→ℝ)=(fun x:ℝ=>x⁻¹) from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ h
    let F : GraphUnitSphere → SpinRealMatrix := fun d => g (y d)
    have step : Tendsto F (𝓝 directionMark) (𝓝 (F directionMark)) :=
      (gC.continuousAt : ContinuousAt F directionMark).tendsto
    have matrixStep : Tendsto (fun p : SpinRealMatrix => p⁻¹) (𝓝 (F directionMark)) (𝓝 ((F directionMark)⁻¹)) :=
      (continuousAt_matrix_inv (F directionMark) hc).tendsto
    change Tendsto ((fun p : SpinRealMatrix => p⁻¹) ∘ F) (𝓝 directionMark) (𝓝 ((F directionMark)⁻¹))
    exact matrixStep.comp step
  have ih(i j:Ix3):Continuous (fun directionMark=>(g (y directionMark))⁻¹ i j):=(continuous_apply j).comp ((continuous_apply i).comp iv)
  have dk(i:Ix3):Continuous (fun directionMark=>((g (y directionMark))⁻¹ *ᵥ d directionMark) i):=by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    exact (((ih i 0).mul (dc 0)).add ((ih i 1).mul (dc 1))).add ((ih i 2).mul (dc 2))
  have cc:Continuous c:=continuous_const.mul (((vc.pow 2).sub (wc.pow 2)).max (tc.mul ((vc.pow 2).add (wc.pow 2))))
  have Kc:Continuous K:=continuous_pi fun i=>by
    change Continuous (fun directionMark=>c directionMark*e directionMark i-((v directionMark)^2+(w directionMark)^2)*z directionMark i-2*((g (y directionMark))⁻¹ *ᵥ d directionMark) i)
    exact ((cc.mul (ec i)).sub (((vc.pow 2).add (wc.pow 2)).mul (zc i))).sub (continuous_const.mul (dk i))
  have back:(fun directionMark=>actualSpinFrame (g (y directionMark)) *ᵥ X directionMark)=K:=by
    funext directionMark
    unfold X
    rw [Matrix.mulVec_mulVec,(actual_spin_coframe_dual_exact _ (sm directionMark) (po directionMark)).2,Matrix.one_mulVec]
  have coord:Continuous (fun directionMark:GraphUnitSphere=>directionMark.val.ofLp):=continuous_pi fun i=>
    (PiLp.continuous_apply 2 (fun _ :Ix3=>ℝ) i).comp continuous_subtype_val
  have eq (directionMark:GraphUnitSphere):‖y directionMark‖^2=r^2:=by
    have h:‖directionMark.val‖=1:=by simpa only [dist_zero_right] using mem_sphere.mp directionMark.property
    change ‖r • directionMark.val‖^2=r^2
    rw [norm_smul,Real.norm_eq_abs,h,mul_one,sq_abs]
  have sphere:=on_a_true_spherical_family_the_weighted_flux_is_continuous_from_the_actual_coordinate_current_even_if_angular_legs_are_not_continuously_selected
    (g∘y) actualC30RWholeCoordinateSphereFrame (fun directionMark:GraphUnitSphere=>directionMark.val.ofLp) (fun _=>r) X sm po ne
    (fun directionMark=>(actualC30RWholeCoordinateSphereFrame_rows directionMark).1) (fun directionMark=>(actualC30RWholeCoordinateSphereFrame_rows directionMark).2)
    gC coord continuous_const (back.symm ▸ Kc)
  have cont:Continuous (fun directionMark=>area directionMark*err directionMark):=by
    simpa only [area,eq,value,nr,Function.comp_apply] using sphere
  exact ⟨sn,cont,cont.aestronglyMeasurable⟩

#print axioms the_same_actual_Gauss_current_and_metric_read_in_the_literal_original_harmonic_observer_regardless_of_its_Hodge_hand
#print axioms the_literal_original_coordinate_sphere_needs_no_Hodge_hand_to_measure_its_true_Gauss_outgoing_density
end
end EMClassification.Tod3.C30RSeatFlux
