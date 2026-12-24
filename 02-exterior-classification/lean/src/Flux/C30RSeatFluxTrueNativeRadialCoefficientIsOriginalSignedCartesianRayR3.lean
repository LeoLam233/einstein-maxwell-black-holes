import _native_ldh_flux_15.C30RSeatFluxSamePhysicalADMFieldWorksForBothSignedGrowingRayOrders

/-! The scalar used by the original growing radial ODE is the physical
evaluation of the same one-form on the same radial vector. A change of
Hodge hand affects neither this scalar nor its rate in the true ADM
radius; the original E★, Z, Gram and radial vector are all transported
together. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
variable {X : Type*} [TopologicalSpace X] {C : ActualSpatialMetricAtlas X}
variable {t b : X→ℝ} {E Z : RestActualSpatialDivergenceField C}

theorem actual_the_genuine_radial_ode_coefficient_in_the_native_hodge_chart_is_the_same_original_cartesian_signed_pairing
    (G : ActualUnreflectedPhysicalPairedGeometry t b E Z)
    (k : OpenPartialHomeomorph X SpaceModel) (a : X) (L : SpaceModel≃L[ℝ]SpaceModel)
    (sub : k.source⊆(C.chart a).source) (read : ∀q∈k.source,C.chart a q=L (k q))
    (y : SpaceModel) (hy : y∈k.target)
    (hs : ∀p z,z∈(C.chart p).target→∀i j,C.metric p z i j=C.metric p z j i)
    (hp : ∀p z,z∈(C.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric p z) v) :
    let h:=originalSelectedHarmonicMetric C k y
    let e:=actualSpinCoframe h *ᵥ (L.symm (E.vector a (L y))).ofLp
    let z:=actualSpinCoframe h *ᵥ (L.symm (Z.vector a (L y))).ofLp
    actualNativeElectricCoefficient (C.metric a) (actualPhysicalTransportNativeEPlus E Z a) (L y) (L y)/2 =
      dot3 (e-(1/2:ℝ) • z) (actualSpinCoframe h *ᵥ y.ofLp) := by
  intro h e z
  let B:=actualSpatialTransferMatrix L.toContinuousLinearMap
  let J:=C.metric a (L y)
  let P:=actualPhysicalTransportEPlusVector E Z a (L y)
  let V:=L.symm P
  have q:=k.map_target hy
  have chartEq : C.chart a (k.symm y)=L y := by
    rw [read _ q,k.right_inv hy]
  have atJ : L y∈(C.chart a).target := chartEq ▸ (C.chart a).map_source (sub q)
  obtain ⟨changeH,symH,posH,_⟩ :=
    the_same_actual_Gauss_current_and_metric_read_in_the_literal_original_harmonic_observer_regardless_of_its_Hodge_hand
      G k a L sub read y hy hs hp
  have gramH := (actual_spin_coframe_gram_positive h symH posH).1
  have gramJ := (actual_spin_coframe_gram_positive J (hs a (L y) atJ) (hp a (L y) atJ)).1
  have bY : B.mulVec y.ofLp=(L y).ofLp := actual_spatial_transfer_vector _ _
  have bV : B.mulVec V.ofLp=P.ofLp := by
    change B.mulVec (fun i=>V i)=(fun i=>P i)
    rw [show B.mulVec (fun i=>V i)=(fun i=>L V i) from actual_spatial_transfer_vector _ _]
    rw [show L V=P from L.apply_symm_apply P]
  have sumE : e-(1/2:ℝ) • z=actualSpinCoframe h *ᵥ V.ofLp := by
    have Vread : V=L.symm (E.vector a (L y))-(1/2:ℝ) • L.symm (Z.vector a (L y)) := by
      change L.symm (E.vector a (L y)-(1/2:ℝ) • Z.vector a (L y))=_
      rw [map_sub,map_smul]
    change (actualSpinCoframe h *ᵥ (L.symm (E.vector a (L y))).ofLp)-
      (1/2:ℝ) • (actualSpinCoframe h *ᵥ (L.symm (Z.vector a (L y))).ofLp) = _
    rw [Vread]
    change _=actualSpinCoframe h *ᵥ
      ((L.symm (E.vector a (L y))).ofLp-(1/2:ℝ) • (L.symm (Z.vector a (L y))).ofLp)
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul]
  have rawPair : dotProduct y.ofLp (h *ᵥ V.ofLp)=dotProduct (L y).ofLp (J *ᵥ P.ofLp) := by
    change h=B.transpose*J*B at changeH
    rw [changeH,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec,bV,bY,dotProduct_comm (J *ᵥ P.ofLp)]
  have readNative :
      actualNativeElectricCoefficient (C.metric a) (actualPhysicalTransportNativeEPlus E Z a) (L y) (L y)/2=
        dotProduct (L y).ofLp (J *ᵥ P.ofLp) := by
    change (2*dotProduct (L y).ofLp
      ((actualSpinCoframe J).transpose *ᵥ (actualSpinCoframe J *ᵥ P.ofLp)))/2 = _
    rw [Matrix.mulVec_mulVec,gramJ]
    ring
  rw [readNative,sumE,←rawPair]
  have sameDot (v w:V3) : dot3 v w=dotProduct v w := by
    simp [dot3,dotProduct,Fin.sum_univ_three] <;> ring
  rw [sameDot]
  calc
    _=dotProduct y.ofLp (((actualSpinCoframe h).transpose*actualSpinCoframe h) *ᵥ V.ofLp) :=
      congrArg (fun M:SpinRealMatrix=>dotProduct y.ofLp (M *ᵥ V.ofLp)) gramH.symm
    _=_ := by rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]

theorem actual_the_same_signed_original_logarithmic_ray_price_is_uniform_in_the_actual_native_hodge_chart
    (G : ActualUnreflectedPhysicalPairedGeometry t b E Z)
    (k : OpenPartialHomeomorph X SpaceModel) (a : X) (L : SpaceModel≃L[ℝ]SpaceModel)
    (unit : ∀y:SpaceModel,‖L y‖=‖y‖)
    (sub : k.source⊆(C.chart a).source) (read : ∀q∈k.source,C.chart a q=L (k q))
    (hs : ∀p z,z∈(C.chart p).target→∀i j,C.metric p z i j=C.metric p z j i)
    (hp : ∀p z,z∈(C.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric p z) v)
    (s₀ K : ℝ) (sp : 0≤s₀)
    (target : ∀y:SpaceModel,Real.exp s₀≤‖y‖→y∈k.target) :
    let h:=originalSelectedHarmonicMetric C k
    let e:=fun y=>actualSpinCoframe (h y) *ᵥ (L.symm (E.vector a (L y))).ofLp
    let z:=fun y=>actualSpinCoframe (h y) *ᵥ (L.symm (Z.vector a (L y))).ofLp
    let ray:=fun y:SpaceModel=>dot3 (e y-(1/2:ℝ) • z y) (actualSpinCoframe (h y) *ᵥ y.ofLp)
    (∀theta:GraphUnitSphere,∀s≥s₀,|ray (actualSpinPolarLog (theta,s))-1|≤K*((1+s)/Real.exp s)) →
    ∀y:SpaceModel,Real.exp s₀≤‖y‖→
      |actualNativeElectricCoefficient (C.metric a) (actualPhysicalTransportNativeEPlus E Z a) y y/2-1|
        ≤ K*((1+Real.log ‖y‖)/‖y‖) := by
  intro h e z ray price y hy
  let x := L.symm y
  have LX : L x=y:=L.apply_symm_apply y
  have rn : ‖x‖=‖y‖:=(unit x).symm.trans (congrArg norm LX)
  have xr : Real.exp s₀≤‖x‖:=rn.symm ▸ hy
  have xp : 0<‖x‖:=(Real.exp_pos s₀).trans_le xr
  let xi : GraphUnitSphere := ⟨‖x‖⁻¹ • x,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xp),inv_mul_cancel₀ xp.ne']⟩
  have pol : actualSpinPolarLog (xi,Real.log ‖x‖)=x := by
    change Real.exp (Real.log ‖x‖) • (‖x‖⁻¹ • x)=x
    rw [Real.exp_log xp,smul_smul,mul_inv_cancel₀ xp.ne',one_smul]
  have late : s₀≤Real.log ‖x‖:=(Real.le_log_iff_exp_le xp).2 xr
  have fixed:=price xi (Real.log ‖x‖) late
  rw [pol,Real.exp_log xp] at fixed
  have cost:=actual_the_genuine_radial_ode_coefficient_in_the_native_hodge_chart_is_the_same_original_cartesian_signed_pairing
    G k a L sub read x (target x xr) hs hp
  change actualNativeElectricCoefficient (C.metric a) (actualPhysicalTransportNativeEPlus E Z a) (L x) (L x)/2=ray x at cost
  rw [LX] at cost
  rw [cost,←rn]
  exact fixed
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.actual_the_genuine_radial_ode_coefficient_in_the_native_hodge_chart_is_the_same_original_cartesian_signed_pairing
#print axioms EMClassification.Tod3.C30RSeatFlux.actual_the_same_signed_original_logarithmic_ray_price_is_uniform_in_the_actual_native_hodge_chart
