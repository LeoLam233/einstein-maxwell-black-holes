import integration_tod3.RecoveryActualOriginalOrbitalLapseAndNativeSpaceHaveNoStationaryJetBeforeModels
import integration_tod3.RecoveryActualNativeOriginalRankOneTensorsBeforeAnySpinOrModelCoordinates

/-! The physical zero-shift inverse determines the undivided Killing
quotient of the old metric on every original tangent pair. In the
static branch this tensor is exactly the developing Euclidean Gram
form. One can use the actual smooth old horizon reference to measure
development lengths without measuring the graph's clock derivative or
dividing by a lapse going to zero. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry MPCenters ConverseGlue StationaryRotation ChartCovariance
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_static_inverse_before_any_development_pays_the_undivided_stationary_quotient_with_no_clock_or_lapse_denominator
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (F:MetricField M) (original:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u F z)
    (z:H.actualOutsideOpen) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let x:=z.val
    let q:=H.actualOrbitProjection z
    let T:=D.a⁻¹ • H.T x
    let N:=Real.exp (u q)
    let J:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H C q) x
    ContMDiff CutModel STModel ∞ σ →
    H.g x T T= -(mpScale N)*N^2 ∧ ∀v w:TVec x,
      -(H.g x T T)*H.g x v w+H.g x T v*H.g x T w=
        N^2*endMatrixPair (C.metric q (C.chart q q)) (J v) (J w) := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro x q T N J smooth
  let N₀:=actualRecoveryOriginalOrbitLapse H u
  let dt:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  let d:=mpScale N
  let A:=rankOneInv T ((1-d) • dt.toLinearMap)
  let h:=C.metric q (C.chart q q)
  have scale:N₀ x=N:=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
  have dp:0<d:=by
    change 0<((1+N)^2)⁻¹
    have nn:0<N:=Real.exp_pos _
    positivity
  have tT:dt T=1:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ smooth z
  have jT:J T=0:=(actual_recovery_original_lapse_and_each_native_orbit_chart_annihilate_original_T H D σ C u z q D.a⁻¹).2
  have tf(v:TVec x):dt (A v)=d*dt v:=by
    change dt (v-((1-d)*dt v) • T)=_
    rw [map_sub,map_smul,tT,smul_eq_mul]
    ring
  have xf(v:TVec x):J (A v)=J v:=by
    change J (v-((1-d)*dt v) • T)=_
    rw [map_sub,map_smul,jT,smul_zero,sub_zero]
  have read(v w:TVec x):H.g x v w=
      d⁻¹*(-N^2*dt (A v)*dt (A w)+endMatrixPair h (J (A v)) (J (A w))):=by
    have old:=(original z v w).1
    change H.g x v w=(mpScale (N₀ x))⁻¹*
      (-(N₀ x)^2*dt (rankOneInv T ((1-mpScale (N₀ x)) • dt.toLinearMap) v)*
        dt (rankOneInv T ((1-mpScale (N₀ x)) • dt.toLinearMap) w)+
       endMatrixPair h (J (rankOneInv T ((1-mpScale (N₀ x)) • dt.toLinearMap) v))
        (J (rankOneInv T ((1-mpScale (N₀ x)) • dt.toLinearMap) w))) at old
    rw [scale] at old
    exact old
  have normal(v w:TVec x):H.g x v w= -d*N^2*dt v*dt w+d⁻¹*endMatrixPair h (J v) (J w):=by
    rw [read,tf,tf,xf,xf]
    field_simp [dp.ne']
    <;> ring
  have mixed(v:TVec x):H.g x T v= -d*N^2*dt v:=by
    rw [normal,tT,jT]
    simp [endMatrixPair]
  have tt:H.g x T T= -d*N^2:=by rw [mixed,tT,mul_one]
  refine ⟨tt,fun v w=>?_⟩
  rw [tt,normal v w,mixed v,mixed w]
  field_simp [dp.ne']
  <;> ring

theorem kn_actual_the_same_native_static_developing_map_measures_the_undivided_original_Killing_quotient_at_every_genuine_spacetime_event
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (F:MetricField M) (original:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u F z)
    (Y:OrbitSpace H.flow H.outside→SpaceModel)
    (reg:∀q y,y∈(C.chart q).target→ContDiffAt ℝ ∞ (Y∘(C.chart q).symm) y ∧
      (actualNativeSpatialJacobian (Y∘(C.chart q).symm) y).transpose*actualNativeSpatialJacobian (Y∘(C.chart q).symm) y=
        Real.exp (u ((C.chart q).symm y))^2 • C.metric q y)
    (z:H.actualOutsideOpen) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let x:=z.val
    let q:=H.actualOrbitProjection z
    let T:=D.a⁻¹ • H.T x
    let y:=actualRecoveryExtendDOC H (0:SpaceModel) (Y∘H.actualOrbitProjection)
    let J:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel y x
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q →
    ContMDiffAt STModel NativeSpaceModel ∞ y x ∧
      ∀v w:TVec x,(∑i:Ix3,(J v) i*(J w) i)= -(H.g x T T)*H.g x v w+H.g x T v*H.g x T w := by
  let B:=OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel B:=H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ B:=H.actualOrbitIsManifold
  intro x q T y J ss wc
  let e:=C.chart q
  let Q:M→B:=actualRecoveryExtendDOC H q H.actualOrbitProjection
  let X:=actualRecoveryOriginalNativeOrbitRead H C q
  let dX:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel X x
  let Yq:=Y∘e.symm
  have q0:Q x=q:=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
  have read(r:H.actualOutsideOpen):(D.product.symm r).2=H.actualOrbitProjection r:=by
    have a:=D.orbit (D.product.symm r).1 (D.product.symm r).2
    rw [Prod.mk.eta,D.product.apply_symm_apply] at a
    exact a.symm
  have Qs:ContMDiffAt STModel CutModel ∞ Q x:=by
    apply (contMDiffAt_subtype_iff (I:=STModel) (I':=CutModel) (U:=H.actualOutsideOpen) (f:=Q) (x:=z)).mp
    have a:(fun r:H.actualOutsideOpen=>Q r.val)=(fun r=>(D.product.symm r).2):=
      funext fun r=>(actual_recovery_extended_DOC_read_on_its_physical_source H _ _ r).trans (read r).symm
    rw [a]
    exact (contMDiff_snd.comp D.productInverseSmooth).contMDiffAt
  have wx:q∈e.source:=C.memSource q
  have Xg:X=ᶠ[𝓝 x](e∘Q):=(H.actualOutside_isOpen.eventually_mem z.property).mono fun r hr=>by
    let r':H.actualOutsideOpen:=⟨r,hr⟩
    have rd : Q r = H.actualOrbitProjection r' :=
      actual_recovery_extended_DOC_read_on_its_physical_source H _ _ r'
    change X r=e (Q r)
    rw [rd]
    exact actual_recovery_extended_DOC_read_on_its_physical_source H _ _ r'
  have sm : ContMDiffAt CutModel NativeSpaceModel ∞ (e : B → SpaceModel) (Q x) := by
    rw [q0]
    exact wc
  have Xs:ContMDiffAt STModel NativeSpaceModel ∞ X x:=
    (sm.comp x Qs).congr_of_eventuallyEq Xg
  have sr:∀ᶠ r in 𝓝 x,Q r∈e.source:=Qs.continuousAt.eventually (e.open_source.eventually_mem (q0.symm ▸ wx))
  have yg:y=ᶠ[𝓝 x](Yq∘X):=by
    filter_upwards [H.actualOutside_isOpen.eventually_mem z.property,Xg,sr] with r hr xx rr
    let r':H.actualOutsideOpen:=⟨r,hr⟩
    change y r=Y (e.symm (X r))
    rw [xx,show e.symm ((e∘Q) r)=Q r from e.left_inv rr]
    have a:y r=Y (H.actualOrbitProjection r'):=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ r'
    exact a.trans (congrArg Y (actual_recovery_extended_DOC_read_on_its_physical_source H _ _ r').symm)
  have x0:X x=e q:=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
  have y0:=reg q (e q) (e.map_source wx)
  have ys:ContMDiffAt NativeSpaceModel NativeSpaceModel ∞ Yq (X x):=
    contMDiffAt_iff_contDiffAt.mpr (x0.symm ▸ y0.1)
  have dr:∀v:TVec x,J v=fderiv ℝ Yq (e q) (dX v):=by
    have h:=((ys.mdifferentiableAt (by simp)).hasMFDerivAt.comp x (Xs.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq yg
    intro v
    change mfderiv STModel NativeSpaceModel y x v=_
    rw [h.mfderiv]
    change mfderiv NativeSpaceModel NativeSpaceModel Yq (X x) (dX v)=_
    rw [mfderiv_eq_fderiv,x0]
    rfl
  refine ⟨(ys.comp x Xs).congr_of_eventuallyEq yg,fun v w=>?_⟩
  have G:=y0.2
  rw [show (C.chart q).symm (e q)=q from e.left_inv wx] at G
  calc
    _=endMatrixPair (Real.exp (u q)^2 • C.metric q (e q)) (dX v) (dX w):=by
      rw [dr v,dr w]
      exact actual_recovery_same_native_development_pairs_arbitrary_vectors Yq _ _ G _ _
    _=(Real.exp (u q))^2*endMatrixPair (C.metric q (e q)) (dX v) (dX w):=by
      unfold endMatrixPair
      simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    _=_:=((kn_actual_the_original_static_inverse_before_any_development_pays_the_undivided_stationary_quotient_with_no_clock_or_lapse_denominator H D σ C u F original z ss).2 v w).symm
end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_static_inverse_before_any_development_pays_the_undivided_stationary_quotient_with_no_clock_or_lapse_denominator
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_native_static_developing_map_measures_the_undivided_original_Killing_quotient_at_every_genuine_spacetime_event
