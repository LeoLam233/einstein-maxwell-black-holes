import TOD6_OTHER_END_ACTUAL_C30R_THE_REGISTERED_ORIGINAL_STATIONARY_PRODUCT_ITSELF_PAYS_ITS_EXACT_TIME_AND_THREE_PHYSICAL_PROJECTION_COLUMNS_FOR_ANY_SMOOTH_SECTION_IN_AN_ARBITRARY_RECEIVING_CHART_R5
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_SPACETIME_FRAME_OF_AN_EMBEDDED_SPACELIKE_SECTION_AND_THE_REAL_STATIONARY_PRODUCT_GIVE_THE_EXACT_SIGNED_JACOBIAN_OF_ITS_ORBIT_PROJECTION_EVEN_AT_CRITICAL_POINTS_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_POSITIVE_CAUSAL_CONORMAL_ANNIHILATES_THE_SAME_SMOOTH_SECTION_SUBSPACE_COLUMNS_AND_MAKES_THEIR_REAL_INDUCED_METRIC_STRICTLY_POSITIVE_WITHOUT_STATIONARY_TRANSVERSALITY_R3
import integration_tod3.RestActualNativeSectionSignLocal
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_INTERIOR_WRITTEN_SECTION_GERM_SURVIVES_TAKING_ITS_DISTINGUISHED_COMPONENT_R4
import integration_tod3.SpinActualSpatialVolumeAtlas
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod4

/-- In dimension three, reflecting the source parameters changes the actual
Jacobian sign once.  This proof uses the two physical four-frame signs at
the SAME event; neither of the two unoriented spatial charts need be positive. -/
private theorem originalOnePointPhysicalSourceSign
    (A B d r σ:ℝ)(anz:A≠0)(positive:0<r)(law:r*A=B*d)(unit:σ*σ=1)
    (target:σ*restMassActualDetOrientation B=1):
    0<(σ*restMassActualDetOrientation A)*d:=by
  have nz:B≠0:=by
    intro h
    simp only [h,restMassActualDetOrientation,abs_zero,div_zero,mul_zero,zero_ne_one] at target
  have hn:σ*B=|B|:=by
    have eq:σ*B/|B|=1:=by rw [mul_div_assoc];exact target
    simpa only [one_mul] using (div_eq_iff (abs_ne_zero.mpr nz)).mp eq
  have pm:0<σ*B:=hn.symm ▸ abs_pos.mpr nz
  have aa:0<A / |A| * A:=by
    rw [div_mul_eq_mul_div]
    exact div_pos (mul_self_pos.mpr anz) (abs_pos.mpr anz)
  have total:0<(σ*B)*((σ*restMassActualDetOrientation A)*d):=by
    calc
      0<r*(A / |A| * A):=mul_pos positive aa
      _=(A/|A|)*(B*d):=by rw [←law];ring
      _=(σ*σ)*((A/|A|)*(B*d)):=by rw [unit,one_mul]
      _=_:=by unfold restMassActualDetOrientation;ring
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos pm.le h)) total

/-- Anchor the actual stationary product at the material point of the true
section. The physical sign of a positive receiving chart may then be read in
the very same ambient chart as the source, with no appeal to an orientation
transport along a different portion of a Killing orbit. -/
theorem ClassificationInput.the_real_future_timelike_far_event_of_the_given_cooriented_section_calibrates_its_genuine_spatial_projection_jacobian_against_the_actual_original_oriented_stationary_product
    (H:ClassificationInput (M:=M) (S:=S))(G:Set H.outside)(o:ActualOrientationOn H.outside)
    (c:OpenPartialHomeomorph G SpaceModel)(x:SpaceModel)(cx:x∈c.target)
    (fit:ActualS1CoorientedInteriorPhysicalGerm H G (c.symm x).val):
    let N:=H.actualOutsideOpen; let Q:=OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    let χ:SpaceModel→N:=fun y=>(c.symm y).val
    let j:=fun y:SpaceModel=>(χ y).val
    let p:=j x;let q:=H.actualOrbitProjection (χ x)
    ∀(m:M),let b:=extChartAt STModel m
      p∈b.source→ContMDiffAt NativeSpaceModel STModel ∞ χ x→Injective (fderiv ℝ (b∘j) x)→
      FutureTimelike H.g H.timeDirection p (H.T p)→
      ∀(t:N→ℝ)(E:N≃ℝ×Q),ContMDiff STModel RModel ∞ t→
        ContMDiff (RModel.prod CutModel) STModel ∞ E.symm→
        (∀v:N,E v=(t v,H.actualOrbitProjection v))→
        (∀u:ℝ,∀w:Q,(E.symm (u,w)).val=H.flow.eval u (E.symm (0,w)).val)→t (χ x)=0→
      ∀(a:OpenPartialHomeomorph Q SpaceModel),q∈a.source→
        ContMDiffAt CutModel NativeSpaceModel ∞ a q→ContMDiffAt NativeSpaceModel CutModel ∞ a.symm (a q)→
        let j₀:=fun y:SpaceModel=>(E.symm (0,a.symm y)).val
        restMassActualNativeSectionPointSign H o j₀ (a q)=1→
        let A:=(restMassActualSectionFrame (writtenTime H.timeDirection m (b p)) (fderiv ℝ (b∘j) x)).det
        0<(o.sign m (b p)*restMassActualDetOrientation A)*
          (actualSpatialJacobian ((a:Q→SpaceModel)∘(H.actualOrbitProjection∘χ)) x).det:=by
  classical
  intro N Q
  let _ : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro χ j p q m b inside cs inj tim t E ts inv coord flow zero a qs fwd back j₀ target A
  let y:=a q
  let z:ℝ×SpaceModel:=(0,y)
  let V:=fun w:ℝ×SpaceModel=>b (E.symm (w.1,a.symm w.2)).val
  let K:SpaceModel→L[ℝ]SpaceTimeModel:=(fderiv ℝ V z).comp (ContinuousLinearMap.inr ℝ ℝ SpaceModel)
  let U:=a∘(H.actualOrbitProjection∘χ)
  let R:=fderiv ℝ (b∘j) x
  let T:=chartForward m p (H.T p)
  let O:=writtenTime H.timeDirection m (b p)
  let D:=fderiv ℝ U x
  have cp:=H.the_actual_registered_stationary_product_at_its_own_clock_supplies_all_physical_derivatives_of_the_true_one_section_projection_into_its_given_orbit_chart
     t E ts inv coord flow χ x cs a qs fwd back m inside
  have vz:ContDiffAt ℝ ∞ V z:=by
    have h:=cp.2.2.1
    change ContDiffAt ℝ ∞ V (t (χ x),y) at h
    exact (show (t (χ x),y)=z from Prod.ext zero rfl) ▸ h
  have columns(v:SpaceModel):R v=fderiv ℝ (t∘χ) x v • T+K (D v):=by
    have h:=cp.2.2.2.2.2.2 v
    change R v= fderiv ℝ (t∘χ) x v • T+((fderiv ℝ V (t (χ x),y)).comp (ContinuousLinearMap.inr ℝ ℝ SpaceModel)) (D v) at h
    rwa [zero] at h
  have event:j₀ y=p:=by
    change (E.symm (0,a.symm (a q))).val=(χ x).val
    rw [a.left_inv qs,←zero]
    exact congrArg (fun n:N=>n.val) ((congrArg E.symm (coord (χ x))).symm.trans (E.symm_apply_apply (χ x)))
  have jsm:ContMDiffAt NativeSpaceModel STModel ∞ j x:=
    (contMDiff_subtype_val (I:=STModel) (U:=N)).contMDiffAt.comp x cs
  have pair:ContMDiffAt NativeSpaceModel (RModel.prod CutModel) ∞ (fun w:SpaceModel=>((0:ℝ),a.symm w)) y:=
    contMDiffAt_const.prodMk back
  have j₀smooth:ContMDiffAt NativeSpaceModel STModel ∞ j₀ y:=
    (contMDiff_subtype_val (I:=STModel) (U:=N)).contMDiffAt.comp y (inv.contMDiffAt.comp y pair)
  have j₀out:j₀ y∈H.outside:=(E.symm (0,a.symm y)).property
  have j₀in:j₀ y∈b.source:=event.symm ▸ inside
  have tj:writtenGenerator H.flow m (b p)=T:=by
    rw [writtenGenerator_eq_actual H m _ (b.map_source inside)]
    change (mfderiv STModel STModel b (b.symm (b p))) (H.T (b.symm (b p)))=T
    rw [b.left_inv inside]
    rfl
  let I:SpaceModel→L[ℝ]ℝ×SpaceModel:=ContinuousLinearMap.inr ℝ ℝ SpaceModel
  have tangent:fderiv ℝ (b∘j₀) y=K:=by
    have dV:HasFDerivAt V (fderiv ℝ V z) (I y):=(vz.differentiableAt (by simp)).hasFDerivAt
    exact (dV.comp y I.hasFDerivAt).fderiv
  have tf:(restMassActualNativeSectionAmbientFrame H j₀ m y).det=(restMassActualSectionFrame T K).det:=by
    unfold restMassActualNativeSectionAmbientFrame
    rw [show extChartAt STModel m (j₀ y)=b p from congrArg b event,tj,tangent]
  have orient:o.sign m (b p)*restMassActualDetOrientation (restMassActualSectionFrame T K).det=1:=by
    have ind:=rest_mass_actual_native_section_induced_sign_independent H o j₀ y m (j₀ y) j₀smooth j₀out j₀in (mem_extChartAt_source _)
    change o.sign m (b (j₀ y))*restMassActualDetOrientation (restMassActualNativeSectionAmbientFrame H j₀ m y).det=restMassActualNativeSectionPointSign H o j₀ y at ind
    simpa only [event,tf] using ind.trans target
  have obs:O=chartForward m p (H.timeDirection p):=by
    change (mfderiv STModel STModel b (b.symm (b p))) (H.timeDirection (b.symm (b p)))=_
    rw [b.left_inv inside]
    rfl
  obtain ⟨W,d,wo,pw,dc,po,germ⟩:=fit.2
  let df : TVec p →L[ℝ] ℝ := mfderiv STModel RModel d p
  let J:=mfderiv STModel STModel b p
  let Ib:=mfderiv STModel STModel b.symm (b p)
  let ℓ:SpaceTimeModel→L[ℝ]ℝ:=df.comp Ib
  have ji(v:TVec p):Ib (J v)=v:=physicalTangent_chart_right_inverse_at_source m p inside v
  have co:=H.the_actual_positive_causal_coorientation_of_the_same_section_gives_its_true_spatial_writer_strict_positive_physical_gram_at_every_interior_point
    G c x cx j m d (Eventually.of_forall fun _=>rfl) inside jsm inj
    ((dc.contMDiffAt (wo.mem_nhds pw)).mdifferentiableAt (by simp)) (po p pw) germ
  have ob:0<ℓ O:=by
    rw [obs]
    change (0 : ℝ) < (df (Ib (J (H.timeDirection p))) : ℝ)
    rw [ji]
    exact co.2.2.1
  have timepos:0<ℓ T:=by
    change (0 : ℝ) < (df (Ib (J (H.T p))) : ℝ)
    rw [ji]
    exact po p pw (H.T p) ⟨tim.1.le,tim.2⟩
  have dwrite:R=J.comp (mfderiv NativeSpaceModel STModel j x):=rest_mass_actual_native_section_transfer_deriv j x m jsm inside
  have null(v:SpaceModel):ℓ (R v)=0:=by
    change df (Ib (R v))=0
    rw [dwrite]
    change (df (Ib (J (mfderiv NativeSpaceModel STModel j x v))) : ℝ) = 0
    rw [ji]
    exact co.2.1 v
  have dets:=originalSection_the_actual_future_coorientation_and_the_true_stationary_product_columns_give_the_exact_signed_jacobian_of_the_orbit_projection_and_its_true_far_sign
    O T R K ℓ (fderiv ℝ (t∘χ) x) D ob inj null columns
  have un:o.sign m (b p)*o.sign m (b p)=1:=by
    have ins:b p∈(extChartAt STModel m).target:=b.map_source inside
    have out:b.symm (b p)∈H.outside:=by rw [b.left_inv inside];exact (χ x).property
    rcases o.sign_unit m (b p) ins out with h|h <;> rw [h] <;> norm_num
  exact originalOnePointPhysicalSourceSign A (restMassActualSectionFrame T K).det
    (actualSpatialTransferMatrix D).det (ℓ T/ℓ O) (o.sign m (b p)) dets.1 (div_pos timepos ob) dets.2.1 un orient
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_real_future_timelike_far_event_of_the_given_cooriented_section_calibrates_its_genuine_spatial_projection_jacobian_against_the_actual_original_oriented_stationary_product
