import _native_ldh_flux_15.C30RSeatFluxLiteralHarmonicObserverEitherHodgeHand
import _native_ldh_flux_15.C30RSeatFluxParityGraph
import C30RSeatSpin.UnscaledSignedRayField
import C30RSeatSpin.CalibratedSignedTransport
import integration_tod3.SpinActualPhysicalScalarTransportResidual
import integration_tod3.SpinActualNativeSquaredAmplitudePropagation

/-! The logarithmic radial propagation uses E★ ± Z/2 itself, not
a selected coordinate copy of the Maxwell field. Both real fields
are read in the literal original ADM chart, including when the
actual Hodge chart has reversed a spatial axis. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 RestHarmonic SpinClifford SpinEnd
  SpinEnd.C30RSeatSpin SwitchedFlux PairedGeometry StationaryRotation StationaryTransform
  StationaryRicci ChartCovariance Recovery KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false

section IndividualReads
variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
variable {t R:M→ℝ} {E Z:RestActualSpatialDivergenceField A}

/-- Two actual evaluations of the switch, (v,w)=(1,0) and (1,1),
recover the two individual fields. The determinant is nonzero on
the late original band t<1. This reuses the exact native chart
current rather than doing the chart covariance proof twice. -/
theorem actual_the_individual_same_EStar_and_Z_are_their_literal_original_ADM_vectors_in_either_Hodge_hand
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (k:OpenPartialHomeomorph M SpaceModel) (a:M) (M₀:SpaceModel≃L[ℝ]SpaceModel)
    (S:k.source⊆(A.chart a).source) (read:∀q∈k.source,A.chart a q=M₀ (k q))
    (y:SpaceModel) (hy:y∈k.target) (t₁:t (k.symm y)<1)
    (hs:∀p z,z∈(A.chart p).target→∀i j,A.metric p z i j=A.metric p z j i)
    (hp:∀p z,z∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v) :
    let q:=k.symm y
    let Q:=(originalSelectedHarmonicTriad A k y).transpose
    let g:=originalSelectedHarmonicMetric A k y
    let e:=actualSpinCoframe g *ᵥ (M₀.symm (E.vector a (M₀ y))).ofLp
    let z:=actualSpinCoframe g *ᵥ (M₀.symm (Z.vector a (M₀ y))).ofLp
    Q *ᵥ EStar (G.S q) (G.fE q) (G.b q)=e ∧
      Q *ᵥ cross3 (G.X q) (G.S q).c=z := by
  intro q Q g e z
  let e₀:=Q *ᵥ EStar (G.S q) (G.fE q) (G.b q)
  let z₀:=Q *ᵥ cross3 (G.X q) (G.S q).c
  let t₀:=t q
  have T:t₀<1:=t₁
  have row (v w:ℝ) :
      (2*max (v^2-w^2) (t₀*(v^2+w^2))) • e₀-(v^2+w^2) • z₀ =
      (2*max (v^2-w^2) (t₀*(v^2+w^2))) • e-(v^2+w^2) • z := by
    have h:=(the_same_actual_Gauss_current_and_metric_read_in_the_literal_original_harmonic_observer_regardless_of_its_Hodge_hand
      G k a M₀ S read y hy hs hp).2.2.2.2 v w
    have th : (G.S (k.symm y)).t=t₀ := (G.threshold q).symm
    simpa only [testCurrent,Matrix.mulVec_sub,Matrix.mulVec_smul,th] using h
  have L (j:Ix3) : 2*e₀ j-z₀ j=2*e j-z j:=by
    have r:=congrFun (row 1 0) j
    simpa only [one_pow,zero_pow (by decide : 2≠0),sub_zero,add_zero,mul_one,max_eq_left T.le,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,one_mul] using r
  let b:=2*max 0 (2*t₀)
  have bv:b<4:=by
    have z:max 0 (2*t₀)<2:=max_lt (by norm_num) (by nlinarith only [T])
    dsimp [b]
    linarith only [z]
  have W (j:Ix3) : b*e₀ j-2*z₀ j=b*e j-2*z j := by
    simpa only [one_pow,sub_self,show (1:ℝ)+1=2 by norm_num,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      mul_comm t₀ (2:ℝ),b] using congrFun (row 1 1) j
  have he:e₀=e:=by
    funext j
    have r:(b-4)*(e₀ j-e j)=0:=by nlinarith only [W j,L j]
    exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left (sub_ne_zero.mpr bv.ne))
  exact ⟨he,funext fun j=>by rw [he] at L; linarith only [L j]⟩
end IndividualReads

local notation "ST" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace ST M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Signed radial propagation with the actual graph, phase, Maxwell
field and spatial Gram. The output is the fixed ADM-coordinate
reading of E★ and Z themselves, not a pointwise proxy chosen to
satisfy the transport estimate. -/
theorem actual_the_original_ADM_receipt_and_same_weak_graph_control_the_radial_drift_of_both_real_signed_currents_in_either_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) {R₀:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D R₀ k)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    {t b₀:OrbitSpace H.flow H.outside→ℝ} {E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t b₀ E Z) (K:OrbitSpace H.flow H.outside→M3)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    (a:OrbitSpace H.flow H.outside) (L₀:SpaceModel≃L[ℝ]SpaceModel)
    (sub:k.source⊆(C.chart a).source) (read:∀q∈k.source,C.chart a q=L₀ (k q))
    (A:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let f:=Filter.comap (fun y:SpaceModel=>‖y‖) atTop
    let q:=fun y:SpaceModel=>k.symm y
    let g:=originalSelectedHarmonicMetric C k
    let Q:=fun y=>(originalSelectedHarmonicTriad C k y).transpose
    let L:=trueOuterErnstLapse H τ D
    let γ:=fun y=>restActualPhysicalOrbitMetric D.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
    let En:=fun y=>actualSpinCoframe (g y) *ᵥ (L₀.symm (E.vector a (L₀ y))).ofLp
    let Zn:=fun y=>actualSpinCoframe (g y) *ᵥ (L₀.symm (Z.vector a (L₀ y))).ofLp
    let ray:=fun (s:ℝ) (y:SpaceModel)=>dot3 (En y-(s/2) • Zn y) ((actualSpinCoframe (g y)) *ᵥ y.ofLp)
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p z,z∈(C.chart p).target→∀i j,C.metric p z i j=C.metric p z j i) →
    (∀p z,z∈(C.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric p z) v) →
    (∀ᶠy in f,t (q y)<1) →
    (∀ᶠy in f,ActualGraphOnMeasuredOpticalMetric (γ y) (g y) (L y) (G.S (q y)).n
       (Q y *ᵥ G.X (q y)) A ‖D.sameADMMass⁻¹ • y‖) →
    (∃R≥1,∃B≥0,∀y:SpaceModel,R≤‖y‖→∀s:ℝ,|s|≤1→
      |ray s y-fderiv ℝ (Real.log ∘ L) y y|≤B/‖y‖) ∧
    (∃s₀≥0,∃B≥0,∀sn:ℝ,|sn|≤1→∀directionLabel:GraphUnitSphere,∀s≥s₀,
      (∀u≥s,|ray sn (actualSpinPolarLog (directionLabel,u))-1|≤B*((1+u)/Real.exp u)) ∧
      (ContinuousOn (fun u=>ray sn (actualSpinPolarLog (directionLabel,u))) (Ici s)→
        IntegrableOn (fun u=>ray sn (actualSpinPolarLog (directionLabel,u))-1) (Ici s) ∧
        (∫ u in Ici s,|ray sn (actualSpinPolarLog (directionLabel,u))-1|)≤4*B*Real.exp (-s/2))) := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro f q g Q L γ En Zn ray cs cis sym pd tm graph
  have far:Tendsto (fun y:SpaceModel=>‖y‖) f atTop:=tendsto_comap
  let sf:=fun y=>changePairedFrame (Q y) (G.S (q y))
  let ef:=fun y=>Q y *ᵥ G.fE (q y)
  let xf:=fun y=>signedComparisonShift (Q y) (G.X (q y))
  let phase:=Complex.mk (Real.cos θ) (Real.sin θ)
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  let Er:=fun z=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ z)
  let Φ:=fun z=>phase*D.A.toPhysicalChart.complexPotential (restTimeWrittenSlice τ z)
  have unit:Complex.normSq phase=1:=by
    simpa [phase,Complex.normSq_apply,pow_two] using Real.cos_sq_add_sin_sq θ
  have target:∀ᶠy in f,y∈k.target:=(far.eventually_gt_atTop R₀).mono (fun _ z=>by rw [mark.1];exact z)
  have data:∀ᶠy in f,
      ((∀i j,g y i j=g y j i) ∧ (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (g y) v)) ∧
      OriginalOpticalScalarRimAt γ g Er Φ L (sf y) (ef y) (xf y) y A D.sameADMMass ∧
      G.b (q y)= -(actualWeakErnstP Er y).im ∧ (Q y).transpose*Q y=1 := by
    filter_upwards [target,graph] with y hy gj
    have hq:C.chart (q y) (q y)∈(C.chart (q y)).target :=
      (C.chart (q y)).map_source (C.memSource (q y))
    obtain ⟨s,p,rows,bq,ort,_⟩:=the_true_optical_graph_gives_all_ADM_scalar_flux_inputs_in_either_orientation_of_the_measured_frame
      H D mark σ sec C θ y hy (G.S (q y)) (K (q y)) (G.fE (q y)) (G.X (q y)) (G.db (q y)) (G.b (q y)) A
      (book _) (cs _) (cis _) (sym _ _ hq) (pd _ _ hq) gj
    exact ⟨⟨s,p⟩,rows,bq,ort⟩
  obtain ⟨TV,ZV,β,B,two,locals⟩:=
    the_original_graph_and_its_measured_fields_give_the_full_true_spherical_radial_data_without_any_test_amplitudes
    H τ D mp phase unit id g sf ef xf A far (data.mono (fun _ d=>d.1)) (data.mono (fun _ d=>d.2.1))
  obtain ⟨P,pp,err⟩:=actual_unscaled_physical_field_rows_pay_both_signed_radial_errors_on_their_own_original_ray
    g TV ZV Er Φ β L sf ef xf id B D.sameADMMass (by linarith only [two]) mp far locals
  have all:∀ᶠy in f,∀s:ℝ,|s|≤1→|ray s y-fderiv ℝ (Real.log ∘ L) y y|≤P/‖y‖:=by
    filter_upwards [target,tm,err,data] with y hy ty ey dy
    obtain ⟨Eread,Zread⟩:=actual_the_individual_same_EStar_and_Z_are_their_literal_original_ADM_vectors_in_either_Hodge_hand
      G k a L₀ sub read y hy ty sym pd
    have Cread:cross3 (xf y) (sf y).c=Zn y := by
      change cross3 (signedComparisonShift (Q y) (G.X (q y))) (Q y *ᵥ (G.S (q y)).c)=Zn y
      rw [←every_true_orthogonal_triad_transports_the_same_physical_cross_through_its_signed_comparison_shift _ dy.2.2.2,Zread]
    have Start:EStar (sf y) (ef y) (G.b (q y))=En y := by
      change EStar (sf y) (ef y) (G.b (q y)) =
        actualSpinCoframe (originalSelectedHarmonicMetric C k y) *ᵥ (L₀.symm (E.vector a (L₀ y))).ofLp
      rw [←Eread]
      unfold EStar
      rw [Matrix.mulVec_sub,Matrix.mulVec_smul] <;> rfl
    intro s hs
    have out:=ey s hs
    change |dot3 (EStar (sf y) (ef y) (-(actualWeakErnstP Er y).im) -
      (s/2) • cross3 (xf y) (sf y).c)
      ((actualSpinCoframe (g y)) *ᵥ y.ofLp) - fderiv ℝ (fun z:SpaceModel => Real.log (L z)) y y| ≤ P / ‖y‖ at out
    rw [←dy.2.2.1,Start,Cread] at out
    exact out
  obtain ⟨u,hu,inc⟩:=Filter.mem_comap.mp all
  obtain ⟨a,ha⟩:=eventually_atTop.mp hu
  have cost:∃a≥1,∃B≥0,∀y:SpaceModel,a≤‖y‖→∀s:ℝ,|s|≤1→
      |ray s y - fderiv ℝ (fun z:SpaceModel => Real.log (L z)) y y| ≤ B / ‖y‖ :=
    ⟨max 1 a,le_max_left _ _,P,pp,fun y hy=>inc (ha _ ((le_max_right _ _).trans hy))⟩
  exact ⟨cost,original_logarithmic_lapse_and_uniform_field_difference_give_all_signed_radial_transport_tails H τ D mp ray cost⟩

section OnTheNativeRays
variable {X:Type*} [TopologicalSpace X] {A:ActualSpatialMetricAtlas X}

/-- An actual vector/current and the actual logarithmic radial
tangent are read by the same pulled Gram in the two observers.
Unlike a normal of a cut, the radial tangent is the raw vector y
itself; no unit-frame assumption is inserted into the ray price. -/
theorem actual_the_radial_scalar_EPlus_coefficient_is_the_same_physical_pairing_in_raw_and_native_coordinates
    (E Z:RestActualSpatialDivergenceField A) (p:X) (R:SpaceModel≃L[ℝ]SpaceModel)
    (g:SpatialCov2) (y:SpaceModel)
    (hs:∀i j,A.metric p (R y) i j=A.metric p (R y) j i)
    (hp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p (R y)) v)
    (gs:∀i j,g y i j=g y j i) (gp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (g y) v)
    (matchGram:g y=(actualSpatialTransferMatrix R.toContinuousLinearMap).transpose*
      A.metric p (R y)*actualSpatialTransferMatrix R.toContinuousLinearMap) :
    let en:=actualSpinCoframe (g y) *ᵥ (R.symm (E.vector p (R y))).ofLp
    let zn:=actualSpinCoframe (g y) *ᵥ (R.symm (Z.vector p (R y))).ofLp
    actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p) (R y) (R y)/2 =
      dot3 (en-(1/2:ℝ) • zn) (actualSpinCoframe (g y) *ᵥ y.ofLp) := by
  intro en zn
  let J:=actualSpatialTransferMatrix R.toContinuousLinearMap
  let C:=actualSpinCoframe (A.metric p (R y))
  let U:=actualSpinCoframe (g y)
  let E₀:V3:=(R.symm (E.vector p (R y))).ofLp
  let Z₀:V3:=(R.symm (Z.vector p (R y))).ofLp
  let V:=E₀-(1/2:ℝ) • Z₀
  have jz (w:SpaceModel) : J *ᵥ (R.symm w).ofLp=w.ofLp := by
    calc
      _ = (R (R.symm w)).ofLp := actual_spatial_transfer_vector R.toContinuousLinearMap _
      _ = _ := congrArg (fun z:SpaceModel=>z.ofLp) (R.apply_symm_apply w)
  have jy : J *ᵥ y.ofLp=(R y).ofLp:=actual_spatial_transfer_vector R.toContinuousLinearMap y
  have e : J *ᵥ V=(actualPhysicalTransportEPlusVector E Z p (R y)).ofLp := by
    unfold V
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul]
    have jE:J *ᵥ E₀=(E.vector p (R y)).ofLp:=jz _
    have jZ:J *ᵥ Z₀=(Z.vector p (R y)).ofLp:=jz _
    rw [jE,jZ] <;> rfl
  have hG:C.transpose*C=A.metric p (R y):=(actual_spin_coframe_gram_positive _ hs hp).1
  have gG:U.transpose*U=g y:=(actual_spin_coframe_gram_positive _ gs gp).1
  have hC : actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p) (R y) (R y)/2 =
      dot3 (C *ᵥ (J *ᵥ V)) (C *ᵥ (J *ᵥ y.ofLp)) := by
    rw [jy,e]
    let W:= (actualPhysicalTransportEPlusVector E Z p (R y)).ofLp
    calc
      _=dot3 (R y).ofLp (C.transpose *ᵥ (C *ᵥ W)):=by
        simp only [actualNativeElectricCoefficient,actualPhysicalTransportNativeEPlus,W,C,dot3,Fin.sum_univ_three]
        ring
      _=dot3 (C *ᵥ (R y).ofLp) (C *ᵥ W):=
        (dot_on_transposed_legs C (R y).ofLp (C *ᵥ W)).symm
      _=_:=by simp only [W,dot3];ring
  have cov : dot3 (C *ᵥ (J *ᵥ V)) (C *ᵥ (J *ᵥ y.ofLp))=
      dot3 (U *ᵥ V) (U *ᵥ y.ofLp) := by
    calc
      _=dot3 (J *ᵥ V) (A.metric p (R y) *ᵥ (J *ᵥ y.ofLp)):=by
        rw [dot_on_transposed_legs,Matrix.mulVec_mulVec,hG]
      _=dot3 V (g y *ᵥ y.ofLp):=by
        have JG:g y=J.transpose*A.metric p (R y)*J:=matchGram
        rw [dot_on_transposed_legs,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,JG] <;> simp only [Matrix.mul_assoc]
      _=_:=by rw [dot_on_transposed_legs,Matrix.mulVec_mulVec,gG]
  have v : U *ᵥ V=en-(1/2:ℝ) • zn := by
    unfold V en zn
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul] <;> rfl
  rw [hC,cov,v]

theorem actual_the_original_unscaled_EPlus_radial_price_can_be_used_directly_on_the_physical_native_chart_without_requiring_positive_raw_determinant
    (E Z:RestActualSpatialDivergenceField A) (p:X) (R:SpaceModel≃L[ℝ]SpaceModel)
    (unit:∀y,‖R y‖=‖y‖) (g:SpatialCov2) (T C₀:ℝ)
    (gh:∀y:SpaceModel,T≤‖y‖→
      (∀i j,A.metric p (R y) i j=A.metric p (R y) j i) ∧
      (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p (R y)) v) ∧
      (∀i j,g y i j=g y j i) ∧ (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (g y) v) ∧
      g y=(actualSpatialTransferMatrix R.toContinuousLinearMap).transpose*
        A.metric p (R y)*actualSpatialTransferMatrix R.toContinuousLinearMap)
    (price:∀y:SpaceModel,T≤‖y‖→
      let en:=actualSpinCoframe (g y) *ᵥ (R.symm (E.vector p (R y))).ofLp
      let zn:=actualSpinCoframe (g y) *ᵥ (R.symm (Z.vector p (R y))).ofLp
      |dot3 (en-(1/2:ℝ) • zn) (actualSpinCoframe (g y) *ᵥ y.ofLp)-1|≤
        C₀*((1+Real.log ‖y‖)/‖y‖)) :
    ∀x:SpaceModel,T≤‖x‖→
      |actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p) x x/2-1|≤
        C₀*((1+Real.log ‖x‖)/‖x‖) := by
  intro x hx
  let y:=R.symm x
  have yx : R y=x:=R.apply_symm_apply x
  have rad : ‖y‖=‖x‖ := by rw [←unit y,yx]
  obtain ⟨hs,hp,gs,gp,gR⟩:=gh y (rad.symm ▸ hx)
  have w:=actual_the_radial_scalar_EPlus_coefficient_is_the_same_physical_pairing_in_raw_and_native_coordinates
    E Z p R g y hs hp gs gp gR
  rw [←yx,w,unit]
  exact price y (rad.symm ▸ hx)

#print axioms actual_the_radial_scalar_EPlus_coefficient_is_the_same_physical_pairing_in_raw_and_native_coordinates
#print axioms actual_the_original_unscaled_EPlus_radial_price_can_be_used_directly_on_the_physical_native_chart_without_requiring_positive_raw_determinant
end OnTheNativeRays

#print axioms actual_the_individual_same_EStar_and_Z_are_their_literal_original_ADM_vectors_in_either_Hodge_hand
#print axioms actual_the_original_ADM_receipt_and_same_weak_graph_control_the_radial_drift_of_both_real_signed_currents_in_either_chart
end
end EMClassification.Tod3.C30RSeatFlux
