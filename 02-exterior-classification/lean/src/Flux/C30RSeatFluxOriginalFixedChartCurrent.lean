import _native_ldh_flux_15.C30RSeatFluxTrueSphereFrameAndNormal
import _native_ldh_flux_15.C30RSeatFluxEnds
import integration_tod3.SpinActualOneSidedTrueCompactSequence
import integration_tod3.SpinActualSpatialChartCurvature

/-! Read the outgoing switched current in one actual whole end chart, not
in a varying choice of Gauss center chart. The two terms become the actual
smooth coordinate fields E* and Z. Consequently the true radial flux can
be measured without assuming measurability of either the moving coframe
or the arbitrary angular frame choice. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry Recovery ChartCovariance
open EMClassification.PairedFlux
open scoped Topology BigOperators Matrix ContDiff
noncomputable section
set_option autoImplicit false

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
variable {t R:M→ℝ} {E Z:RestActualSpatialDivergenceField A}

theorem the_actual_chosen_Gauss_current_in_one_fixed_native_chart_is_exactly_its_own_switched_pair_of_smooth_physical_coordinate_fields
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (a:M) (y:SpaceModel) (hy:y∈(A.chart a).target)
    (v w:ℝ) :
    let q:=(A.chart a).symm y
    let h:=A.metric q (A.chart q q)
    let g:=A.metric a y
    let J:=originalSelectedHarmonicJacobian A (A.chart a) y
    let U:=actualSpinCoframe h*J*actualSpinFrame g
    let c:=2*max (v^2-w^2) (t q*(v^2+w^2))
    (∀i j,h i j=h j i) → (∀z:Tangent,z≠0→0<spinPhysicalQuadratic h z) →
    (∀i j,g i j=g j i) → (∀z:Tangent,z≠0→0<spinPhysicalQuadratic g z) →
    g=originalSelectedHarmonicMetric A (A.chart a) y ∧ U.transpose*U=1 ∧
    U.transpose *ᵥ testCurrent (G.S q) (G.fE q) (G.X q) (G.b q) v w=
      actualSpinCoframe g *ᵥ (c • (E.vector a y).ofLp-(v^2+w^2) • (Z.vector a y).ofLp) := by
  intro q h g J U c hs hp gs gp
  have inA:q∈(A.chart a).source:=(A.chart a).map_target hy
  have qy:A.chart a q=y:=(A.chart a).right_inv hy
  have overlap:q∈(A.chart a).source∩(A.chart q).source:=⟨inA,A.memSource q⟩
  have same:g=J.transpose*h*J:=by
    have old:=A.metricTransition a q q overlap
    rw [qy] at old
    exact old
  obtain ⟨unit,_,_⟩:=each_actual_unsigned_metric_transition_gives_its_canonical_two_sided_isometric_triad h g J hs hp gs gp same
  change U.transpose*U=1 at unit
  let C₀:=actualSpinCoframe h
  let F₀:=actualSpinFrame h
  let C₁:=actualSpinCoframe g
  let F₁:=actualSpinFrame g
  have c₀:C₀*F₀=1:=(actual_spin_coframe_dual_exact h hs hp).1
  have c₁:F₁*C₁=1:=(actual_spin_coframe_dual_exact g gs gp).2
  have readField (W:RestActualSpatialDivergenceField A) :
      J *ᵥ (W.vector a y).ofLp=(W.vector q (A.chart q q)).ofLp:=by
    have d:=W.changes a q q overlap
    rw [qy] at d
    exact (actual_spatial_transfer_vector (fderiv ℝ (A.transition a q) y) (W.vector a y)).trans
      (congrArg (fun K:SpaceModel=>K.ofLp) d)
  have harmonize (W:RestActualSpatialDivergenceField A) (B:V3)
      (own:(W.vector q (A.chart q q)).ofLp=F₀ *ᵥ B) :
      U.transpose *ᵥ B=C₁ *ᵥ (W.vector a y).ofLp:=by
    have push:U *ᵥ (C₁ *ᵥ (W.vector a y).ofLp)=B:=by
      calc
        _=((C₀*J*F₁)*C₁) *ᵥ (W.vector a y).ofLp:=by rw [Matrix.mulVec_mulVec]
        _=C₀ *ᵥ (J *ᵥ (W.vector a y).ofLp):=by
          rw [Matrix.mul_assoc (C₀*J),c₁,Matrix.mul_one,←Matrix.mulVec_mulVec]
        _=B:=by rw [readField W,own,Matrix.mulVec_mulVec,c₀,Matrix.one_mulVec]
    rw [←push,Matrix.mulVec_mulVec,unit,Matrix.one_mulVec]
  have eRead:=harmonize E (EStar (G.S q) (G.fE q) (G.b q)) (G.electric q)
  have zRead:=harmonize Z (cross3 (G.X q) (G.S q).c) (G.rotation q)
  refine ⟨same,unit,?_⟩
  simp only [testCurrent,Matrix.mulVec_sub,Matrix.mulVec_smul,eRead,zRead,←G.threshold q,c,C₁] <;> rfl

theorem the_fixed_original_native_metric_reads_its_true_gradient_in_the_same_physical_frame
    (h:SpatialCov2) (y:SpaceModel) (L:SpaceModel→ℝ)
    (sym:∀i j,h y i j=h y j i) (pos:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) :
    let d:=actualNativeScalarAxisDifferential L y
    actualNativeFrameD h L y=actualSpinCoframe (h y) *ᵥ ((h y)⁻¹ *ᵥ d) := by
  intro d
  let P:=actualSpinCoframe (h y)
  let F:=actualSpinFrame (h y)
  have hP:P.transpose*P=h y:=(actual_spin_coframe_gram_positive (h y) sym pos).1
  obtain ⟨PF,FP⟩:=actual_spin_coframe_dual_exact (h y) sym pos
  change P*F=1 at PF
  change F*P=1 at FP
  have left:(F*F.transpose)*(h y)=1:=by
    calc
      _=(F*F.transpose)*(P.transpose*P):=by rw [hP]
      _=F*((P*F).transpose*P):=by simp only [Matrix.transpose_mul];noncomm_ring
      _=1:=by rw [PF,Matrix.transpose_one,Matrix.one_mul,FP]
  have inv:(h y)⁻¹=F*F.transpose:=Matrix.inv_eq_left_inv left
  change F.transpose *ᵥ d=P *ᵥ ((h y)⁻¹ *ᵥ d)
  rw [inv,Matrix.mulVec_mulVec,←Matrix.mul_assoc,PF,Matrix.one_mul]

theorem the_actual_outgoing_scalar_difference_has_a_continuous_weighted_density_on_each_true_spherical_family_in_its_one_native_end_chart
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (a:M)
    {Y:Type*} [TopologicalSpace Y] (y:Y→SpaceModel) (dir:Y→V3) (Jpolar:Y→SpinRealMatrix)
    (r v w:Y→ℝ) (L:SpaceModel→ℝ)
    (inside:∀j,y j∈(A.chart a).target)
    (yc:Continuous y) (wc:Continuous dir) (rc:Continuous r) (vc:Continuous v) (wc':Continuous w)
    (radial:∀j,dir j≠0) (orient:∀j,(Jpolar j).transpose*(Jpolar j)=1) (first:∀j i,dir j i=Jpolar j i 0)
    (hs:∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (hp:∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (ts:restActualSpatialWrittenSmooth A t) (Ls:ContDiffOn ℝ ∞ L (A.chart a).target) :
    let q:=fun j=>(A.chart a).symm (y j)
    let g:=fun j=>A.metric a (y j)
    let U:=fun j=>originalSelectedHarmonicTriad A (A.chart a) (y j)
    let n:=fun j=>actualC30RNativeSphereOutwardUnitFrame (g j) (dir j)
    let old:=fun j=>U j *ᵥ n j
    let err:=fun j=>dot3 (old j) (testCurrent (G.S (q j)) (G.fE (q j)) (G.X (q j)) (G.b (q j)) (v j) (w j))-
      2*dot3 ((U j).transpose *ᵥ old j) (actualNativeFrameD (originalSelectedHarmonicMetric A (A.chart a)) L (y j))
    Continuous (fun j=>(r j)^2*restMassNativeSphereTangentGramArea (g j) (Jpolar j)*err j) := by
  intro q g U n old err
  let c:=fun j:Y=>2*max ((v j)^2-(w j)^2) (t (q j)*((v j)^2+(w j)^2))
  let d:=fun j:Y=>actualNativeScalarAxisDifferential L (y j)
  let e:=fun j:Y=>(E.vector a (y j)).ofLp
  let z:=fun j:Y=>(Z.vector a (y j)).ofLp
  let K:=fun j:Y=>c j • e j-((v j)^2+(w j)^2) • z j-(2:ℝ) • ((g j)⁻¹ *ᵥ d j)
  let X:=fun j:Y=>actualSpinCoframe (g j) *ᵥ K j
  have weight(j:Y):err j=dot3 (n j) (X j):=by
    let p:=q j
    have mem:A.chart p p∈(A.chart p).target:=(A.chart p).map_source (A.memSource p)
    obtain ⟨same,orthog,current⟩:=
      the_actual_chosen_Gauss_current_in_one_fixed_native_chart_is_exactly_its_own_switched_pair_of_smooth_physical_coordinate_fields
        G a (y j) (inside j) (v j) (w j) (hs p _ mem) (hp p _ mem) (hs a _ (inside j)) (hp a _ (inside j))
    have Ueq:U j=actualSpinCoframe (A.metric p (A.chart p p))*originalSelectedHarmonicJacobian A (A.chart a) (y j)*actualSpinFrame (g j):=by
      unfold U originalSelectedHarmonicTriad
      rw [←same]
    rw [←Ueq] at orthog current
    have o:(U j).transpose *ᵥ old j=n j:=by unfold old;rw [Matrix.mulVec_mulVec,orthog,Matrix.one_mulVec]
    have grad:=the_fixed_original_native_metric_reads_its_true_gradient_in_the_same_physical_frame (A.metric a) (y j) L (hs a _ (inside j)) (hp a _ (inside j))
    have gradRead:actualNativeFrameD (originalSelectedHarmonicMetric A (A.chart a)) L (y j)=actualSpinCoframe (g j) *ᵥ ((g j)⁻¹ *ᵥ d j):=by
      change (actualSpinFrame (originalSelectedHarmonicMetric A (A.chart a) (y j))).transpose *ᵥ d j=_
      rw [←same]
      exact grad
    change dot3 (U j *ᵥ n j) _-2*dot3 ((U j).transpose *ᵥ old j) _=_
    rw [dot_on_transposed_legs,current,o,gradRead]
    simp only [X,K,Matrix.mulVec_sub,Matrix.mulVec_smul]
    simp [e,z,c,dot3,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul] <;> ring
  have gh(i j:Ix3):Continuous (fun x=>g x i j):=continuousOn_univ.mp
    ((A.metricSmooth a i j).continuousOn.comp yc.continuousOn (fun x _=>inside x))
  have gc:Continuous g:=continuous_pi (fun i=>continuous_pi (fun j=>gh i j))
  have ec:Continuous (fun j=>E.vector a (y j)):=continuousOn_univ.mp
    ((E.smooth a).continuousOn.comp yc.continuousOn (fun j _=>inside j))
  have zc:Continuous (fun j=>Z.vector a (y j)):=continuousOn_univ.mp
    ((Z.smooth a).continuousOn.comp yc.continuousOn (fun j _=>inside j))
  have ee(i:Ix3):Continuous (fun j=>e j i):=(PiLp.continuous_apply 2 (fun _ :Ix3=>ℝ) i).comp ec
  have ze(i:Ix3):Continuous (fun j=>z j i):=(PiLp.continuous_apply 2 (fun _ :Ix3=>ℝ) i).comp zc
  have tc:Continuous (fun j=>t (q j)):=continuousOn_univ.mp
    ((ts a).continuousOn.comp yc.continuousOn (fun j _=>inside j))
  have dc(i:Ix3):Continuous (fun j=>d j i):=continuousOn_univ.mp
    ((SpatialChartCovariance.actual_normCutSpatialPartial_smoothCoefficients L (A.chart a).target (A.chart a).open_target Ls i).continuousOn.comp
      yc.continuousOn (fun j _=>inside j))
  have invC:Continuous (fun j=>(g j)⁻¹):=continuous_iff_continuousAt.mpr fun j=>by
    have d0:(g j).det≠0:=isUnit_iff_ne_zero.mp (actual_native_spin_h_det_unit (g j) (hs a _ (inside j)) (hp a _ (inside j)))
    have iv:ContinuousAt Ring.inverse (g j).det:=by
      rw [show (Ring.inverse:ℝ→ℝ)=(fun x:ℝ=>x⁻¹) from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ d0
    exact (continuousAt_matrix_inv (g j) iv).comp gc.continuousAt
  have ih(i j:Ix3):Continuous (fun x=>(g x)⁻¹ i j):=(continuous_apply j).comp ((continuous_apply i).comp invC)
  have dk(i:Ix3):Continuous (fun j=>((g j)⁻¹ *ᵥ d j) i):=by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    exact (((ih i 0).mul (dc 0)).add ((ih i 1).mul (dc 1))).add ((ih i 2).mul (dc 2))
  have cm:Continuous c:=continuous_const.mul (((vc.pow 2).sub (wc'.pow 2)).max (tc.mul ((vc.pow 2).add (wc'.pow 2))))
  have raw:Continuous K:=continuous_pi fun i=>by
    change Continuous (fun j=>c j*e j i-((v j)^2+(w j)^2)*z j i-2*((g j)⁻¹ *ᵥ d j) i)
    exact ((cm.mul (ee i)).sub (((vc.pow 2).add (wc'.pow 2)).mul (ze i))).sub (continuous_const.mul (dk i))
  have xread: (fun j=>actualSpinFrame (g j) *ᵥ X j)=K:=by
    funext j
    unfold X
    rw [Matrix.mulVec_mulVec,(actual_spin_coframe_dual_exact (g j) (hs a _ (inside j)) (hp a _ (inside j))).2,Matrix.one_mulVec]
  have actual:=on_a_true_spherical_family_the_weighted_flux_is_continuous_from_the_actual_coordinate_current_even_if_angular_legs_are_not_continuously_selected
    g Jpolar dir r X (fun j=>hs a _ (inside j)) (fun j=>hp a _ (inside j)) radial orient first gc wc rc (xread.symm ▸ raw)
  simpa only [weight,n] using actual

#print axioms the_actual_chosen_Gauss_current_in_one_fixed_native_chart_is_exactly_its_own_switched_pair_of_smooth_physical_coordinate_fields
#print axioms the_fixed_original_native_metric_reads_its_true_gradient_in_the_same_physical_frame
#print axioms the_actual_outgoing_scalar_difference_has_a_continuous_weighted_density_on_each_true_spherical_family_in_its_one_native_end_chart
end
end EMClassification.Tod3.C30RSeatFlux
