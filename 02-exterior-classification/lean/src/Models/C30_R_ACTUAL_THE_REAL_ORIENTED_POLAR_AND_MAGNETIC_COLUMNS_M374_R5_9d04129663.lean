import TOD2_C30R_ACTUAL_THE_ENTIRE_REAL_STATIONARY_ACTION_ON_THE_GENUINE_POLAR_SECTION_DIFFERENTIATES_INTO_ITS_ONE_ORIGINAL_KILLING_COLUMN_AND_ALL_THREE_TRUE_SECTION_COLUMNS_AND_PRESERVES_THE_FULL_TRANSFORMED_METRIC_M366_R2
import TOD2_C30R_ACTUAL_THE_TRUE_ORIGINAL_KILLING_COLUMN_AND_GENERATED_SHELL_CHART_FIX_ONE_GLOBAL_PHYSICAL_HODGE_HANDEDNESS_ON_ALL_ANGLES_BEFORE_USING_ANY_NONZERO_FIELD_OR_AXIAL_SAMPLE_M304

/-! The spacetime coframe for a dimensionful shell is fixed by the genuine section and generator. Its positive orientation is the previously constructed shell orientation, multiplied only by the three positive length conversions and the positive time normalization. The very same frame transports arbitrary stationary tensors through the full inverse chart. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 ChartCovariance SpinEnd SpinClifford RestHarmonic StationaryTransform StationaryRotation PairedGeometry
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualNormalizedPolarSectionFrame
    (H:ClassificationInput (M:=M) (S:=S)) (s:SpaceModel→M) (z:SpaceModel) (α m:ℝ):E→L[ℝ]TVec (s z):=
  (axisRead 0).smulRight (α • H.T (s z)) + m⁻¹ • ((mfderiv NativeSpaceModel STModel s z).comp restActualGraphProjection)

theorem kn_actual_the_determinant_of_the_real_mass_and_clock_normalized_polar_section_frame_is_positive_against_the_original_physical_spacetime_Hodge_as_soon_as_its_actual_section_handedness_is_positive
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (s:SpaceModel→M) (z:SpaceModel) (α m:ℝ) (ap:0<α) (mp:0<m)
    (sd:MDifferentiableAt NativeSpaceModel STModel s z) (hand:restMassActualNativeSectionPointSign H o s z=1):
    let x:=s z
    let χ:=extChartAt STModel x
    let V:=mfderiv STModel NativeSpaceTimeModel χ x
    let L:=knActualNormalizedPolarSectionFrame H s z α m
    let J:=fluxTransferMatrix (V.comp L)
    0<o.sign x (χ x)*J.det:=by
  intro x χ V L J
  let A:=restMassActualNativeSectionAmbientFrame H s x z
  let h:=o.sign x (χ x)
  let d:Ix4→ℝ:=Fin.cases α (fun _=>m⁻¹)
  have hx:x∈χ.source:=mem_extChartAt_source x
  have written:writtenGenerator H.flow x (χ x)=V (H.T x):=by
    rw [writtenGenerator_eq_actual H x _ (χ.map_source hx),χ.left_inv hx]
  have cv:MDifferentiableAt STModel NativeSpaceTimeModel χ x:=by
    have a:ContMDiffOn STModel NativeSpaceTimeModel ∞ χ χ.source:=by
      simpa only [χ,extChartAt_source] using (contMDiffOn_extChartAt:ContMDiffOn STModel NativeSpaceTimeModel ∞ (extChartAt STModel x) (chartAt E x).source)
    exact (a.contMDiffAt ((isOpen_extChartAt_source x).mem_nhds hx)).mdifferentiableAt (by simp)
  have spatial(v:SpaceModel):fderiv ℝ (χ∘s) z v=V (mfderiv NativeSpaceModel STModel s z v):=by
    have c:=mfderiv_comp_apply (I:=NativeSpaceModel) (I':=STModel) (I'':=NativeSpaceTimeModel) z cv sd v
    rwa [mfderiv_eq_fderiv] at c
  let ds : SpaceModel →L[ℝ] E := mfderiv NativeSpaceModel STModel s z
  let T₀ : E := H.T x
  have col₀:L (eAxis 0)=α • H.T x:=by
    change (eAxis 0 0) • (α • T₀)+m⁻¹ • ds (restActualGraphProjection (eAxis 0))=α • T₀
    rw [rest_actual_graph_projection_axis0,ds.map_zero,smul_zero,add_zero,show eAxis 0 0=(1:ℝ) by simp [eAxis],one_smul]
  have cols(i:Ix3):L (eAxis i.succ)=m⁻¹ • mfderiv NativeSpaceModel STModel s z (endUnitAxis i):=by
    change (eAxis i.succ 0) • (α • T₀)+m⁻¹ • ds (restActualGraphProjection (eAxis i.succ))=m⁻¹ • ds (endUnitAxis i)
    have hneq : (0:Ix4) ≠ i.succ := by
      intro h
      have he := congrArg Fin.val h
      change 0 = i.val+1 at he
      omega
    have ev : eAxis i.succ 0=(0:ℝ) := by simp [eAxis,hneq,Ne.symm hneq]
    rw [rest_actual_graph_projection_axes,ev,zero_smul,zero_add]
  let V₀ : E →L[ℝ] E := V
  let L₀ : E →L[ℝ] E := L
  have mat:J=A*Matrix.diagonal d:=by
    ext i j
    rw [Matrix.mul_diagonal]
    change fluxTransferMatrix (V₀.comp L₀) i j=A i j*d j
    rw [fluxTransferMatrix_apply,ContinuousLinearMap.comp_apply]
    change V₀ (L₀ (eAxis j)) i=A i j*d j
    refine Fin.cases ?_ (fun k=>?_) j
    · let g₀ : E := writtenGenerator H.flow x (χ x)
      have h : V₀ (L₀ (eAxis 0)) = α • g₀ := by
        calc
          _=V₀ (α • T₀) := congrArg V₀ col₀
          _=α • V₀ T₀ := V₀.map_smul α T₀
          _=_ := congrArg (fun v : E => α • v) written.symm
      change V₀ (L₀ (eAxis 0)) i=g₀ i*α
      exact (congrArg (fun w:E=>w i) h).trans (mul_comm _ _)
    · let a₀ : E := fderiv ℝ (χ∘s) z (endUnitAxis k)
      let a₁ : E := ds (endUnitAxis k)
      have h : V₀ (L₀ (eAxis k.succ)) = m⁻¹ • a₀ := by
        calc
          _=V₀ (m⁻¹ • a₁) := congrArg V₀ (cols k)
          _=m⁻¹ • V₀ a₁ := V₀.map_smul _ _
          _=_ := congrArg (fun v:E=>m⁻¹ • v) (spatial _).symm
      change V₀ (L₀ (eAxis k.succ)) i=a₀ i*m⁻¹
      exact (congrArg (fun w:E=>w i) h).trans (mul_comm _ _)
  have sig:h*(A.det/|A.det|)=1:=hand
  have ne:A.det≠0:=by intro h₀;rw [h₀] at sig;norm_num at sig
  have eq:h*A.det=|A.det|:=by
    have q:h*A.det/|A.det|=1:=by simpa only [mul_div_assoc] using sig
    exact (div_eq_one_iff_eq (abs_ne_zero.mpr ne)).mp q
  have scale:0<∏i:Ix4,d i:=by
    rw [Fin.prod_univ_four]
    change 0<α*m⁻¹*m⁻¹*m⁻¹
    positivity
  change 0<h*J.det
  rw [mat,Matrix.det_mul,Matrix.det_diagonal,←mul_assoc,eq]
  exact mul_pos (abs_pos.mpr ne) scale

theorem kn_actual_the_genuine_full_nonpolar_back_map_transports_every_stationary_physical_two_tensor_to_the_single_actual_section_frame_with_its_exact_squared_mass_factor_on_all_original_tangent_pairs
    (H:ClassificationInput (M:=M) (S:=S)) (s:SpaceModel→M) (back:E→M) (y:E) (m α:ℝ) (mp:0<m)
    (sd:MDifferentiableAt NativeSpaceModel STModel s (restActualGraphProjection y))
    (live:s (restActualGraphProjection y)∈H.outside)
    (same:back=ᶠ[𝓝 y](fun h:E=>H.flow.eval ((m*α)*h 0) (s (restActualGraphProjection h)))):
    let z:=restActualGraphProjection y
    let x:=s z
    let L:=knActualNormalizedPolarSectionFrame H s z α m
    let J:=mfderiv NativeSpaceTimeModel STModel back y
    ∀(A:MetricField M),KnActualOriginalDOCPhysicalTensorInvariant H A →
      ∀v w:E,A (back y) (J v) (J w)=m^2*A x (L v) (L w):=by
  intro z x L J A inv v w
  let t:=(m*α)*y 0
  let K:=mfderiv STModel STModel (H.flow.eval t) x
  have jet:=(kn_actual_the_full_time_and_spatial_differential_of_the_original_Killing_action_on_one_section_is_the_pushforward_of_its_genuine_generator_and_its_true_three_section_columns_at_every_time H s (m*α) y sd).2
  let B := fun h:E=>H.flow.eval ((m*α)*h 0) (s (restActualGraphProjection h))
  let J₀ : E →L[ℝ] E := J
  let J₁ : E →L[ℝ] E := mfderiv NativeSpaceTimeModel STModel B y
  have eqD : J₀ = J₁ := by
    have e := Filter.EventuallyEq.mfderiv_eq (I:=NativeSpaceTimeModel) (I':=STModel) same
    have cv : ((tangentSpaceCast STModel (B y) (back y)).toContinuousLinearMap : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := rfl
    change J₀ = (tangentSpaceCast STModel (B y) (back y)).toContinuousLinearMap.comp J₁ at e
    rw [cv] at e
    have hid : (ContinuousLinearMap.id ℝ E).comp J₁ = J₁ := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    exact e.trans hid
  have row(a:E):J a=K (m • L a):=by
    let ds : SpaceModel →L[ℝ] E := mfderiv NativeSpaceModel STModel s z
    let T₀ : E := H.T x
    have h : J₁ a=K (((m*α)*a 0) • T₀+ds (restActualGraphProjection a)) := jet a
    have f : ((m*α)*a 0) • T₀+ds (restActualGraphProjection a) = m • L a := by
      change ((m*α)*a 0) • T₀+ds (restActualGraphProjection a) =
        m • ((a 0) • (α • T₀)+m⁻¹ • ds (restActualGraphProjection a))
      rw [smul_add,smul_smul,smul_smul,smul_smul,mul_inv_cancel₀ mp.ne',one_smul]
      rw [show m*α*a 0=(m*a 0)*α by ring]
    exact (congrArg (fun L : E →L[ℝ] E => L a) eqD).trans (h.trans (congrArg K f))
  rw [row v,row w,same.self_of_nhds]
  have st:=inv t x live (m • L v) (m • L w)
  change A (H.flow.eval t x) (K (m • L v)) (K (m • L w))=A x (m • L v) (m • L w) at st
  rw [st,(A x (m • L v)).map_smul,(A x).map_smul]
  change m*(m*A x (L v) (L w))=_
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_determinant_of_the_real_mass_and_clock_normalized_polar_section_frame_is_positive_against_the_original_physical_spacetime_Hodge_as_soon_as_its_actual_section_handedness_is_positive
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_full_nonpolar_back_map_transports_every_stationary_physical_two_tensor_to_the_single_actual_section_frame_with_its_exact_squared_mass_factor_on_all_original_tangent_pairs
