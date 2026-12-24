import C30RSeatSpin.OriginalPhysicalTheActualFixedAlphaAmbientTurnHasItsTrueSmoothInverseAndWritesTheSameFinalGraphGermR2
import C30RSeatSpin.OriginalPhysicalTheSameActualFixedAlphaGraphPaysItsIntrinsicScalarFromItsClockFreeWrittenMetricAndThirdHeightJetsR2

/-! The zero-height limit used for pressure is the original cylinder,
not a newly selected positive three-plane. The actual angular
coordinate change fixes the entire true zero section and each of its
three physical tangent columns, although its ambient time column
generally changes. Thus the positive Gram of the original static
model is exactly the limit of the recharted and sheared same graph. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 C30RSeatEnds StationaryRicci ChartCovariance
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "M₃" => (Matrix Ix3 Ix3 ℝ)

private def originalZeroAlphaEmbedding : W→L[ℝ]X :=
  actualAxisRepack.symm.toContinuousLinearMap.comp
    ((0 : W→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ W))

private theorem originalZeroAlphaEmbedding_axis (i : Ix3) :
    originalZeroAlphaEmbedding (endUnitAxis i)=eAxis i.succ := by
  apply actualAxisRepack.injective
  change actualAxisRepack (actualAxisRepack.symm (0,endUnitAxis i))=actualAxisRepack (eAxis i.succ)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change (0:ℝ)=(eAxis i.succ) 0
    simp [eAxis,Fin.succ_ne_zero,Ne.symm]
  · ext j
    change endUnitAxis i j=(eAxis i.succ) j.succ
    simp [eAxis,endUnitAxis,eq_comm]

variable {C : Type*} [TopologicalSpace C] [ChartedSpace Y C] [IsManifold PC ∞ C]

set_option maxHeartbeats 1600000 in
theorem the_true_fixed_alpha_change_fixes_the_actual_zero_height_cylinder_and_all_its_original_three_physical_columns
    (i : C) (Φ : C×ℝ→C) (a : ℝ)
    (ϕ : ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
    (zero : ∀y,Φ (y,0)=y) (grp : ∀y r s,Φ (y,r+s)=Φ (Φ (y,r),s))
    (x : W) (inχ : actualEndFixedAlphaDirection x∈(chartAt Y i).target) :
    let F := actualFixedAlphaOriginalNativeTurn i Φ a
    let z := actualGraphTiltedRepackImmersion (fun _=>0) x
    F z=z ∧ DifferentiableAt ℝ F z ∧ ∀j : Ix3,fderiv ℝ F z (eAxis j.succ)=eAxis j.succ := by
  intro F z
  obtain ⟨Oo,_,fs,_,_,_,_,_,fixed⟩ :=
    the_original_fixed_alpha_room_has_two_actual_smooth_directions_which_move_only_its_own_physical_angle i Φ a ϕ zero grp
  let K := actualEndFixedAlphaDirection ⁻¹' (chartAt Y i).target
  have Ko : IsOpen K := (chartAt Y i).open_target.preimage actualEndFixedAlphaDirection.continuous
  have kk : x∈K := inχ
  let L := originalZeroAlphaEmbedding
  have phase (y : W) :
      L y=actualOriginalFixedAlphaPhaseEquiv (0,actualEndFixedAlphaRadius y,actualEndFixedAlphaDirection y) := by
    apply actualOriginalFixedAlphaPhaseEquiv.symm.injective
    rw [actualOriginalFixedAlphaPhaseEquiv.symm_apply_apply]
    rfl
  have field (y : W) (hy : y∈K) :
      L y∈actualOriginalFixedAlphaPhaseEquiv.symm ⁻¹' actualFixedAlphaOriginalPhaseWindow i Φ a ∧ F (L y)=L y :=
    by
      rw [phase y]
      obtain ⟨b,_,eq,_⟩ := fixed (actualEndFixedAlphaRadius y) (actualEndFixedAlphaDirection y) hy
      exact ⟨b,eq⟩
  have d : DifferentiableAt ℝ F (L x) :=
    (fs.contDiffAt (Oo.mem_nhds (field x kk).1)).differentiableAt (by simp)
  have agree : (F ∘ L)=ᶠ[𝓝 x](L : W→X) :=
    (Ko.eventually_mem kk).mono (fun y hy=>(field y hy).2)
  have chain := (d.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  rw [agree.fderiv_eq,L.hasFDerivAt.fderiv] at chain
  refine ⟨(field x kk).2,d,fun j=>?_⟩
  have t := congrArg (fun A : W→L[ℝ]X=>A (endUnitAxis j)) chain.symm
  change fderiv ℝ F (L x) (L (endUnitAxis j))=L (endUnitAxis j) at t
  change fderiv ℝ F (L x) (eAxis j.succ)=eAxis j.succ
  simpa only [L,originalZeroAlphaEmbedding_axis] using t

set_option maxHeartbeats 2100000 in
theorem the_same_original_ambient_rank_limit_at_zero_height_has_exactly_the_old_positive_screen_in_the_actual_fixed_alpha_chart
    (i : C) (Φ : C×ℝ→C) (a : ℝ)
    (ϕ : ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
    (zero : ∀y,Φ (y,0)=y) (grp : ∀y r s,Φ (y,r+s)=Φ (Φ (y,r),s))
    (x : W) (inχ : actualEndFixedAlphaDirection x∈(chartAt Y i).target)
    (G : Cov2) (T : X→X) (U : X→ℂ) :
    let z := actualGraphTiltedRepackImmersion (fun _=>0) x
    let F := actualFixedAlphaOriginalNativeTurn i Φ a
    let A := actualCoordinatePull F (actualOriginalEndClockFreeWrittenAmbient G T U)
    c30rTod5NativeScaledInducedMetric A (fun _=>0) x=
      nativeOriginalEndSameScaledGram (G z,T z,fun i=>eAxis i.succ,U z) := by
  intro z F A
  obtain ⟨F0,Fd,cols⟩ :=
    the_true_fixed_alpha_change_fixes_the_actual_zero_height_cylinder_and_all_its_original_three_physical_columns i Φ a ϕ zero grp x inχ
  have hJ (j : Ix3) (k : Ix4) :
      actualChartJacobian F z k j.succ=(eAxis j.succ) k := by
    rw [actual_axis_jacobian F z Fd k j.succ,cols j]
  have q : ∀j : Ix3,normCutSpatialPartial (fun _ : W=>(0:ℝ)) x j=0 := by
    intro j
    simp [normCutSpatialPartial]
  ext j k
  change actualFillingAdaptedSpatialMetric
    (actualFillingGraphShearedMetric (A z) (fun j=>normCutSpatialPartial (fun _ : W=>0) x j)) j k=_
  rw [c30rTod5_the_actual_sheared_graph_metric_has_the_same_original_four_physical_pullback_terms,q j,q k]
  simp only [mul_zero,zero_mul,add_zero]
  change actualCoordinatePull F (actualOriginalEndClockFreeWrittenAmbient G T U) z j.succ k.succ=
    actualOriginalEndClockFreeWrittenAmbient G T U z j.succ k.succ
  change F z=z at F0
  let J := actualChartJacobian F z
  let B := actualOriginalEndClockFreeWrittenAmbient G T U z
  have column (i : Ix3) (p : Ix4) : J p i.succ=(eAxis i.succ) p := hJ i p
  change ((J.transpose*actualOriginalEndClockFreeWrittenAmbient G T U (F z))*J) j.succ k.succ=B j.succ k.succ
  rw [F0]
  change ((J.transpose*B)*J) j.succ k.succ=B j.succ k.succ
  simp_rw [Matrix.mul_apply,Matrix.transpose_apply,column,Finset.sum_mul]
  simp [eAxis,mul_ite,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm]

set_option maxHeartbeats 1300000 in
theorem the_actual_corotating_positive_cylinder_determinant_is_the_zero_height_determinant_after_the_true_fixed_alpha_change
    (i : C) (Φ : C×ℝ→C) (a : ℝ)
    (ϕ : ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
    (zero : ∀y,Φ (y,0)=y) (grp : ∀y r s,Φ (y,r+s)=Φ (Φ (y,r),s))
    (x : W) (inχ : actualEndFixedAlphaDirection x∈(chartAt Y i).target)
    (G : Cov2) (T : X→X) (U : X→ℂ) (γ : Y→L[ℝ]Y→L[ℝ]ℝ)
    (Γ r : ℝ) (Γ₀ : 0<Γ) (r₀ : 0<r) (drift y₀ : Y)
    (γs : ∀u v,γ u v=γ v u) (γp : ∀u,u≠0→0<γ u u) :
    let z := actualGraphTiltedRepackImmersion (fun _=>0) x
    let F := actualFixedAlphaOriginalNativeTurn i Φ a
    let A := actualCoordinatePull F (actualOriginalEndClockFreeWrittenAmbient G T U)
    T z=originalChargedFixedAlphaPhaseLinear (0,0,y₀) → U z≠0 →
    (∀j k : Ix4,G z j k=actualNHDegenerateStaticTimeModel γ Γ r drift
      (originalLinearPhaseReading (eAxis j)) (originalLinearPhaseReading (eAxis k))) →
    0<(c30rTod5NativeScaledInducedMetric A (fun _=>0) x).det := by
  intro z F A tz un g
  rw [the_same_original_ambient_rank_limit_at_zero_height_has_exactly_the_old_positive_screen_in_the_actual_fixed_alpha_chart i Φ a ϕ zero grp x inχ G T U]
  change 0<(nativeOriginalEndSameScaledGram (G z,T z,fun j=>eAxis j.succ,U z)).det
  rw [tz]
  have cols : (fun j : Ix3=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL (endUnitAxis j)))=
      (fun j : Ix3=>eAxis j.succ) := by
    funext j
    have zphase : actualOriginalFixedAlphaPhaseEquiv (0,originalCylinderAxisCL (endUnitAxis j))=
        originalZeroAlphaEmbedding (endUnitAxis j) := by
      apply actualOriginalFixedAlphaPhaseEquiv.symm.injective
      rw [actualOriginalFixedAlphaPhaseEquiv.symm_apply_apply]
      rfl
    change actualOriginalFixedAlphaPhaseEquiv (0,originalCylinderAxisCL (endUnitAxis j))=eAxis j.succ
    rw [zphase,originalZeroAlphaEmbedding_axis]
  have paid := (the_true_original_static_model_axis_receipt_pays_the_exact_same_model_bundle_for_the_fixed_alpha_cylinder_Gram
    G z γ Γ r Γ₀ r₀ drift y₀ (U z) un γs γp g).2
  simpa only [cols] using paid

#print axioms the_true_fixed_alpha_change_fixes_the_actual_zero_height_cylinder_and_all_its_original_three_physical_columns
#print axioms the_actual_corotating_positive_cylinder_determinant_is_the_zero_height_determinant_after_the_true_fixed_alpha_change
end
end EMClassification.Tod3.C30RSeatFlux
