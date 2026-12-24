import TOD2_FORWARD_KN_ACTUAL_THE_POSITIVE_HODGE_SPATIAL_RELABELING_IS_A_TRUE_SMOOTH_ORBIT_CHART_WHOSE_ZERO_SECTION_CLOCK_AND_ALL_FOUR_RAW_PRODUCT_COORDINATES_ARE_THE_PHYSICAL_REFLECTION_M87
import integration_tod3.RecoveryActualSamePremodelADMSeedForUnivalentCovering
import integration_tod3.RecoveryActualOriginalStaticGeometryFixesTailBeforeSelectingSpinDevelopment
import integration_tod3.RestActualNativeSpatialSectionPull

namespace EMClassification.Tod3.Recovery
open Set Function Filter RestHarmonic SpinClifford Tod4 StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

def knActualSpatialDomainHodgeSignIsometry : SpaceModel ≃ₗᵢ[ℝ] SpaceModel where
  toLinearEquiv := knActualSpatialDomainSignFlipLinear
  norm_map' v := by
    have sq : ‖knActualSpatialDomainSignFlipLinear v‖^2=‖v‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      change (spatialAxisSign i.succ*v i)^2=(v i)^2
      unfold spatialAxisSign
      split <;> ring
    nlinarith only [sq,norm_nonneg (knActualSpatialDomainSignFlipLinear v),norm_nonneg v]

private theorem its_physical_axis (i:Ix3) :
    knActualSpatialDomainHodgeSignIsometry (endUnitAxis i)=spatialAxisSign i.succ • endUnitAxis i := by
  apply PiLp.ext
  intro j
  change spatialAxisSign j.succ*(if i=j then (1:ℝ) else 0)=spatialAxisSign i.succ*(if i=j then 1 else 0)
  by_cases h:i=j
  · rw [h]
  · simp [h]

private theorem old_section_Gram_precomposed_with_the_marked_axis
    {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    (g:MetricField M) (j:SpaceModel→M) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (ε:Ix3→ℝ)
    (axis:∀i,R (endUnitAxis i)=ε i • endUnitAxis i) (x:SpaceModel)
    (dj:MDifferentiableAt NativeSpaceModel STModel j (R x)) (i k:Ix3) :
    restMassActualNativeSpatialSectionPull (j ∘ R) g x i k=
      (ε i*ε k)*restMassActualNativeSpatialSectionPull j g (R x) i k := by
  let L:=R.toContinuousLinearEquiv.toContinuousLinearMap
  have dR:MDifferentiableAt NativeSpaceModel NativeSpaceModel R x := by
    have c:ContMDiff NativeSpaceModel NativeSpaceModel ∞ R := contMDiff_iff_contDiff.mpr L.contDiff
    exact c.contMDiffAt.mdifferentiableAt (by simp)
  let J:SpaceModel→L[ℝ]TVec (j (R x)):=mfderiv NativeSpaceModel STModel j (R x)
  let Jraw:SpaceModel→L[ℝ]TVec (j (R x)):=mfderiv NativeSpaceModel STModel (j∘R) x
  let K:SpaceModel→L[ℝ]SpaceModel:=mfderiv NativeSpaceModel NativeSpaceModel R x
  have KL:K=L:=by
    change mfderiv NativeSpaceModel NativeSpaceModel R x=L
    rw [mfderiv_eq_fderiv];exact L.fderiv
  have jets(a:Ix3):Jraw (endUnitAxis a)=ε a • J (endUnitAxis a) := calc
    Jraw (endUnitAxis a)=J (K (endUnitAxis a)):=mfderiv_comp_apply x dj dR (endUnitAxis a)
    _=J (L (endUnitAxis a)):=congrArg (fun A:SpaceModel→L[ℝ]SpaceModel=>J (A (endUnitAxis a))) KL
    _=J (ε a • endUnitAxis a):=congrArg (fun v:SpaceModel=>J v) (axis a)
    _=ε a • J (endUnitAxis a):=J.map_smul _ _
  let B:=g (j (R x))
  change B (Jraw (endUnitAxis i)) (Jraw (endUnitAxis k))=(ε i*ε k)*B (J (endUnitAxis i)) (J (endUnitAxis k))
  calc
    _=B (ε i • J (endUnitAxis i)) (ε k • J (endUnitAxis k)) :=
      congrArg₂ (fun u v:TVec (j (R x))=>B u v) (jets i) (jets k)
    _=ε i*(ε k*B (J (endUnitAxis i)) (J (endUnitAxis k))) := by
      simp only [map_smul,_root_.smul_apply,smul_eq_mul]
      ring
    _=_:=(mul_assoc _ _ _).symm

theorem kn_actual_one_original_ADM_end_and_at_most_its_true_spatial_Hodge_axis_relabeling_give_the_same_complete_finite_fiber_price_for_any_genuine_optical_development_without_changing_the_original_dual_or_marked_charges
    {M S B:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (κ:B→M) (h:MetricField M) (Y:B→SpaceModel) (N:B→ℝ) (e w:OpenPartialHomeomorph B SpaceModel)
    (mark:w=e ∨ w=knActualReflectedPhysicalOrbitChart e) (r:ℝ)
    (jC:∀z:SpaceModel,r<‖z‖→MDifferentiableAt NativeSpaceModel STModel (κ∘w.symm) z)
    (coframe:∀z:SpaceModel,r<‖z‖→ContDiffAt ℝ 2 (Y∘w.symm) z ∧
      (actualNativeSpatialJacobian (Y∘w.symm) z).transpose*actualNativeSpatialJacobian (Y∘w.symm) z=
        N (w.symm z)^2 • restMassActualNativeSpatialSectionPull (κ∘w.symm) h z)
    (old:∀z:SpaceModel,r<‖z‖→actualRecoveryStaticGeometryOldMetricAt D.A.toPhysicalChart.metric
      (restTimeWrittenSlice τ z) (restMassActualNativeSpatialSectionPull (κ∘e.symm) h z) (N (e.symm z))) :
    ∃(R O:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (s K:ℝ),
      r≤s ∧ 0≤K ∧ (∀z,w.symm z=e.symm (R z)) ∧
      (∀z,s<‖z‖→DifferentiableAt ℝ (Y∘e.symm) z ∧ ‖Y (e.symm z)-O z‖≤K ∧
        ‖fderiv ℝ (Y∘e.symm) z-O.toContinuousLinearEquiv.toContinuousLinearMap‖≤(1/2:ℝ) ∧
        0<(actualNativeSpatialJacobian (fun y=>O.symm (Y (e.symm y))) z).det) ∧
      ∀z,s<‖z‖→DifferentiableAt ℝ (Y∘w.symm) z ∧ ‖Y (w.symm z)-(R.trans O) z‖≤K ∧
        ‖fderiv ℝ (Y∘w.symm) z-(R.trans O).toContinuousLinearEquiv.toContinuousLinearMap‖≤(1/2:ℝ) := by
  obtain ⟨R,ε,invol,axes,write⟩ : ∃(R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (ε:Ix3→ℝ),
      (∀z,R (R z)=z) ∧ (∀i,R (endUnitAxis i)=ε i • endUnitAxis i) ∧ ∀z,w.symm z=e.symm (R z) := by
    rcases mark with eq|eq
    · refine ⟨LinearIsometryEquiv.refl ℝ SpaceModel,fun _=>1,fun _=>rfl,fun _=>by simp,?_⟩
      subst w;intro z;rfl
    · refine ⟨knActualSpatialDomainHodgeSignIsometry,fun i=>spatialAxisSign i.succ,?_,its_physical_axis,?_⟩
      · intro z;exact knActualSpatialDomainSignFlip.symm_apply_apply z
      · subst w;intro z;rfl
  let L:=R.toContinuousLinearEquiv.toContinuousLinearMap
  let j:=κ∘w.symm
  let f:=Y∘w.symm
  let f₀:=Y∘e.symm
  have jraw:κ∘e.symm=j∘R := by
    funext z;change κ (e.symm z)=κ (w.symm (R z));rw [write,invol]
  have fraw:f₀=f∘R := by
    funext z;change Y (e.symm z)=Y (w.symm (R z));rw [write,invol]
  have freverse:f=f₀∘R := by funext z;exact congrArg Y (write z)
  have radius {a:ℝ} {z:SpaceModel} (hz:a<‖z‖):a<‖R z‖ := by simpa only [R.norm_map] using hz
  have smooth (z:SpaceModel) (hz:r<‖z‖):ContDiffAt ℝ 2 f₀ z := by
    rw [fraw];exact ((coframe (R z) (radius hz)).1).comp z L.contDiff.contDiffAt
  have rawGram (z:SpaceModel) (hz:r<‖z‖):
      (actualNativeSpatialJacobian f₀ z).transpose*actualNativeSpatialJacobian f₀ z=
        N (e.symm z)^2 • restMassActualNativeSpatialSectionPull (κ∘e.symm) h z := by
    have yz:=radius hz
    have cf:=coframe (R z) yz
    have mj:=jC (R z) yz
    have jf:fderiv ℝ f₀ z=(fderiv ℝ f (R z)).comp L := by
      rw [fraw];exact (((cf.1.differentiableAt (by norm_num)).hasFDerivAt).comp z L.hasFDerivAt).fderiv
    have col (k i:Ix3):actualNativeSpatialJacobian f₀ z k i=ε i*actualNativeSpatialJacobian f (R z) k i := by
      rw [actualNativeSpatialJacobian,actual_spatial_transfer_axis,jf]
      change (fderiv ℝ f (R z) (R (endUnitAxis i))) k=ε i*actualSpatialTransferMatrix (fderiv ℝ f (R z)) k i
      rw [actual_spatial_transfer_axis]
      change (fderiv ℝ f (R z) (R (endUnitAxis i))) k=ε i*(fderiv ℝ f (R z) (endUnitAxis i)) k
      simp only [axes,map_smul,PiLp.smul_apply,smul_eq_mul]
    have metric (i k:Ix3):restMassActualNativeSpatialSectionPull (κ∘e.symm) h z i k=
        (ε i*ε k)*restMassActualNativeSpatialSectionPull j h (R z) i k := by
      rw [jraw];exact old_section_Gram_precomposed_with_the_marked_axis h j R ε axes z mj i k
    ext i k
    have sum := congrFun (congrFun cf.2 i) k
    change (∑a,actualNativeSpatialJacobian f (R z) a i*actualNativeSpatialJacobian f (R z) a k)=
      N (w.symm (R z))^2*restMassActualNativeSpatialSectionPull j h (R z) i k at sum
    change (∑a,actualNativeSpatialJacobian f₀ z a i*actualNativeSpatialJacobian f₀ z a k)=_
    calc
      _=(ε i*ε k)*(∑a,actualNativeSpatialJacobian f (R z) a i*actualNativeSpatialJacobian f (R z) a k) := by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro a _;rw [col,col];ring
      _=_ := by
        rw [sum,write,invol]
        change _=N (e.symm z)^2*restMassActualNativeSpatialSectionPull (κ∘e.symm) h z i k
        rw [metric];ring
  have geo (z:SpaceModel) (hz:r<‖z‖) := actual_recovery_original_static_metric_applies_to_every_physical_coframe_development
    D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z) (restMassActualNativeSpatialSectionPull (κ∘e.symm) h z) _
    (old z hz) f₀ z (rawGram z hz)
  obtain ⟨O,s,K,rs,K0,far⟩ := actual_recovery_same_static_premodel_supplies_the_finite_fiber_seed H τ D Y e.symm r
    (fun z hz=>(smooth z hz).contDiffWithinAt) geo
  refine ⟨R,O,s,K,rs,K0,write,far,?_⟩
  intro z hz
  obtain ⟨fd,space,grad,_⟩:=far (R z) (radius hz)
  have jet:HasFDerivAt f ((fderiv ℝ f₀ (R z)).comp L) z := by rw [freverse];exact fd.hasFDerivAt.comp z L.hasFDerivAt
  refine ⟨jet.differentiableAt,?_,?_⟩
  · change ‖Y (w.symm z)-O (R z)‖≤K;rw [write];exact space
  · change ‖fderiv ℝ f z-(R.trans O).toContinuousLinearEquiv.toContinuousLinearMap‖≤(1/2:ℝ)
    rw [jet.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    let A:=fderiv ℝ f₀ (R z)-O.toContinuousLinearEquiv.toContinuousLinearMap
    change ‖A (R v)‖≤(1/2:ℝ)*‖v‖
    calc
      _≤‖A‖*‖R v‖ := A.le_opNorm _
      _≤(1/2:ℝ)*‖v‖ := by rw [R.norm_map];exact mul_le_mul_of_nonneg_right grad (norm_nonneg _)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.knActualSpatialDomainHodgeSignIsometry
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_ADM_end_and_at_most_its_true_spatial_Hodge_axis_relabeling_give_the_same_complete_finite_fiber_price_for_any_genuine_optical_development_without_changing_the_original_dual_or_marked_charges
