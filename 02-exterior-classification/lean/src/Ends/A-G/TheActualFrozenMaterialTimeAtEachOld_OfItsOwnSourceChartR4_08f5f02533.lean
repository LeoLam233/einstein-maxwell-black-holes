import C30RSeatEndsThePhysicalOldSectionFourFrameAndTheActualPositiveSpatialAtlasOfTheVerySameSignedDegreeDetermineTheSameSignOnEveryTrueEndGraphParametrizationR2
import C30RSeatEndsTransferReferenceSign
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
set_option autoImplicit false

/-- An identity at a *single physical event*.  Freeze the end-clock at
the actual value of the height here, and only then differentiate its
three spatial parameters.  The same signed formula holds in either
orientation of the material spatial chart. There is no intermediate
angular chart joining two possibly distant labels. -/
theorem the_true_frozen_time_three_determinant_at_the_actual_event_is_a_strictly_positive_multiple_of_the_actual_future_oriented_spatial_source_jacobian
    (D:SpaceTimeModel→L[ℝ]SpaceTimeModel)(inj:Injective D)
    (W T:SpaceTimeModel)(G V:SpaceModel→L[ℝ]SpaceTimeModel)
    (ℓ:SpaceTimeModel→L[ℝ]ℝ)(dh τ:SpaceModel→L[ℝ]ℝ)(J:SpaceModel→L[ℝ]SpaceModel)
    (ζ σ frame source:ℝ)(y:SpaceModel)
    (obs:0<ℓ W)(trans:0<ζ*ℓ (D (eAxis 0)))(fram:0<frame)
    (old:∀v,G v=dh v • D (eAxis 0)+D (restSpatialToSpaceTime v))
    (zero:∀v,ℓ (G v)=0)(drift:T=ζ • D (eAxis 0)+D (restSpatialToSpaceTime y))
    (frozen:∀v,D (restSpatialToSpaceTime v)=τ v • T+V (J v))
    (ofrom:σ*(restMassActualSectionFrame W G).det=frame*source)
    (oto:0<σ*(restMassActualSectionFrame T V).det):
    let c:=(ζ*ℓ (D (eAxis 0))/ℓ W)*frame/(σ*(restMassActualSectionFrame T V).det)
    0<c ∧ J.det=c*source ∧ |J.det|=c*|source|:=by
  intro c
  let K:=D (eAxis 0)
  let E:=D.comp restSpatialToSpaceTime
  let I:=ContinuousLinearMap.id ℝ SpaceModel
  let F₁:=(restMassActualSectionFrame W G).det
  let F₀:=(restMassActualSectionFrame K E).det
  let F₂:=(restMassActualSectionFrame T V).det
  have left {v w:SpaceModel}{r s:ℝ}
      (h:r • eAxis 0+restSpatialToSpaceTime v=s • eAxis 0+restSpatialToSpaceTime w):v=w:=by
    apply PiLp.ext
    intro i
    change restTimeWrittenSlice r v=restTimeWrittenSlice s w at h
    have hi:=congrArg (fun a:SpaceTimeModel=>a i.succ) h
    exact ((rest_time_written_slice_reads r v i).2).symm.trans
      (hi.trans (rest_time_written_slice_reads s w i).2)
  have gi:Injective G:=by
    intro v w eq
    rw [old,old] at eq
    apply left (r:=dh v) (s:=dh w)
    apply inj
    simpa only [map_add,map_smul] using eq
  have ei:Injective E:=by
    intro v w eq
    apply left (r:=0) (s:=0)
    have hs : restSpatialToSpaceTime v = restSpatialToSpaceTime w := inj (show D (restSpatialToSpaceTime v) = D (restSpatialToSpaceTime w) from eq)
    simpa only [zero_smul,zero_add] using hs
  have im:actualSpatialTransferMatrix I=(1:SpinRealMatrix):=by
    ext i j;rw [actual_spatial_transfer_axis,Matrix.one_apply]
    change (endUnitAxis j) i=_;simp [endUnitAxis,eq_comm]
  have h₁:ℓ K/ℓ W*F₁=F₀:=by
    have v:=(originalSection_the_actual_future_coorientation_and_the_true_stationary_product_columns_give_the_exact_signed_jacobian_of_the_orbit_projection_and_its_true_far_sign
      W K G E ℓ dh I obs gi zero old).2.1
    rw [im,Matrix.det_one,mul_one] at v;exact v
  let inv:SpaceTimeModel≃L[ℝ]SpaceTimeModel:=(LinearEquiv.ofBijective D.toLinearMap
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  let μ:SpaceTimeModel→L[ℝ]ℝ:=(axisRead 0).comp inv.symm.toContinuousLinearMap
  have fromD(v:SpaceTimeModel):μ (D v)=v 0:=congrArg (axisRead 0) (inv.symm_apply_apply v)
  have muK:μ K=1:=fromD _
  have muE(v:SpaceModel):μ (E v)=0:=fromD _
  have muT:μ T=ζ:=by
    change T=ζ • K+E y at drift
    rw [drift,map_add,map_smul,smul_eq_mul,muE,muK,mul_one,add_zero]
  have h₂:ζ*F₀=F₂*J.det:=by
    have v:=(originalSection_the_actual_future_coorientation_and_the_true_stationary_product_columns_give_the_exact_signed_jacobian_of_the_orbit_projection_and_its_true_far_sign
      K T E V μ τ J (by rw [muK];norm_num) ei muE frozen).2.1
    rw [muT,muK,div_one,actual_spatial_transfer_det] at v;exact v
  have cp:0<c:=div_pos (mul_pos (div_pos trans obs) fram) oto
  have exactJ:J.det=c*source:=by
    change J.det=(ζ*ℓ K/ℓ W*frame/(σ*F₂))*source
    have trueEq:(σ*F₂)*J.det=(ζ*ℓ K/ℓ W)*(frame*source):=by
      calc
        _=σ*(ζ*F₀):=by rw [h₂];ring
        _=(ζ*ℓ K/ℓ W)*(σ*F₁):=by rw [←h₁];ring
        _=_:=by rw [ofrom]
    calc
      J.det=((ζ*ℓ K/ℓ W)*(frame*source))/(σ*F₂):=
        (eq_div_iff (show σ*F₂≠0 from oto.ne')).mpr ((mul_comm J.det (σ*F₂)).trans trueEq)
      _=(ζ*ℓ K/ℓ W*frame/(σ*F₂))*source:=by ring
  exact ⟨cp,exactJ,by rw [exactJ,abs_mul,abs_of_pos cp]⟩

/-- The "source" in the preceding computation is the signed spatial
parameter change in the *original* S₁ atlas, not the determinant of
the projection of S₁.  At any chart, of either handedness, the sign
which the measure contributes is exactly the one needed to turn the
fixed-time Jacobian of b into its absolute value. -/
theorem the_native_reference_contribution_has_the_same_sign_as_the_true_old_chart_in_its_original_future_degree_atlas_without_any_preassigned_angular_orientation
    {M S Y:Type*}[TopologicalSpace M][TopologicalSpace S][TopologicalSpace Y]
    [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}(o:ActualOrientationOn H.outside)
    (B B':ActualSpatialMetricAtlas Y)(ι:Y→M)(P:RestActualSpatialSectionCoordinates B ι H.outside)
    (ε:Y→ℝ)(sq:∀p,ε p*ε p=1)(flip:∀p z,B'.chart p z=ε p • B.chart p z)
    (coor:∀p,ε p=P.futurePhysicalSign o p (B.chart p p))
    (rank:∀p y,y∈(B.chart p).target→(P.futureFrameAt p y).det≠0)
    (χ:SpaceModel→Y)(x:SpaceModel)(hc:ContinuousAt χ x)(hs:DifferentiableAt ℝ ((B.chart (χ x))∘χ) x)
    (D:SpaceTimeModel→L[ℝ]SpaceTimeModel)(full:Injective D)
    (T:SpaceTimeModel)(V:SpaceModel→L[ℝ]SpaceTimeModel)(ℓ:SpaceTimeModel→L[ℝ]ℝ)
    (dh τ:SpaceModel→L[ℝ]ℝ)(J:SpaceModel→L[ℝ]SpaceModel)(ζ:ℝ)(Y₀:SpaceModel):
    let p:=χ x;let m:=P.anchor p;let a:=extChartAt STModel m;let σ:=o.sign m (a (ι p))
    let W:=writtenTime H.timeDirection m (a (ι p));let G:=fderiv ℝ (a∘ι∘χ) x
    let j:=(fderiv ℝ ((B'.chart p)∘χ) x).det
    0<ℓ W → 0<ζ*ℓ (D (eAxis 0)) →
    (∀v,G v=dh v • D (eAxis 0)+D (restSpatialToSpaceTime v)) →
    (∀v,ℓ (G v)=0) → T=ζ • D (eAxis 0)+D (restSpatialToSpaceTime Y₀) →
    (∀v,D (restSpatialToSpaceTime v)=τ v • T+V (J v)) →
    0<σ*(restMassActualSectionFrame T V).det →
    ∃c:ℝ,0<c ∧ J.det=c*j ∧ |J.det|=c*|j|:=by
  intro p m a σ W G j ow tr graph zero time frozen tar
  let frame:=|(P.futureFrameAt p (B.chart p p)).det|
  have fp:0<frame:=abs_pos.mpr (rank p _ ((B.chart p).map_source (B.memSource p)))
  have old:σ*(restMassActualSectionFrame W G).det=frame*j:=by
    have v:=(the_actual_cooriented_old_section_chart_of_the_original_signed_degree_gives_the_true_spacetime_four_frame_of_any_parameterization_at_its_own_physical_point
      o B B' ι P ε sq flip coor rank χ x hc hs).1
    change _=frame*(actualSpatialTransferMatrix (fderiv ℝ ((B'.chart p)∘χ) x)).det at v
    rw [actual_spatial_transfer_det] at v
    exact v
  exact ⟨_,the_true_frozen_time_three_determinant_at_the_actual_event_is_a_strictly_positive_multiple_of_the_actual_future_oriented_spatial_source_jacobian
    D full W T G V ℓ dh τ J ζ σ frame j Y₀ ow tr fp graph zero time frozen old tar⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_reference_contribution_has_the_same_sign_as_the_true_old_chart_in_its_original_future_degree_atlas_without_any_preassigned_angular_orientation
