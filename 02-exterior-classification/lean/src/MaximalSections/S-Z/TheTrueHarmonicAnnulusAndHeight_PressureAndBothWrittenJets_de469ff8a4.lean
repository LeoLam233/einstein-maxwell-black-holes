import TOD4_GRAPH_ACTUAL_OUTER_SAME_PHYSICAL_ANNULAR_DIVERGENCE_R4
import TOD4_GRAPH_ACTUAL_OUTER_NONCIRCULAR_TRUE_DRIFT_R2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open Tod3.RestHarmonic Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- An amplitude normalization, distinct from the true spatial
dilation, scales exactly the already measured density row. Its
positive pressure room is the same one, rather than a new equation. -/
theorem c30rTod5_the_same_native_pressure_norm_is_unchanged_and_current_scales_by_the_actual_amplitude_ratio
    (γ:Matrix Ix3 Ix3 ℝ)(Λ σ c:ℝ)(c0:c≠0)(θ p:Ix3→ℝ):
    actualOuterNativePressureNormSquare γ (Λ/c) σ (c • θ) (c • p)=
      actualOuterNativePressureNormSquare γ Λ σ θ p ∧
      ∀i,actualOuterNativePressureRow γ (Λ/c) σ (c • θ) (c • p) i=
        c*actualOuterNativePressureRow γ Λ σ θ p i:=by
  have hj:(c • p+c • θ)=c • (p+θ):=(smul_add _ _ _).symm
  have q:actualOuterNativePressureNormSquare γ (Λ/c) σ (c • θ) (c • p)=
      actualOuterNativePressureNormSquare γ Λ σ θ p:=by
    unfold actualOuterNativePressureNormSquare
    rw [hj,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct]
    simp only [smul_eq_mul]
    field_simp [c0] <;> ring
  refine ⟨q,fun i=>?_⟩
  unfold actualOuterNativePressureRow
  rw [q,hj,Matrix.mulVec_smul]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem c30rTod5_the_true_cartesian_annulus_and_the_actual_height_amplitude_read_the_same_pressure_equation_with_both_jet_scales
    (γ:SpatialCov2)(Λ σ v:SpaceModel→ℝ)(θ:SpaceModel→Ix3→ℝ)
    (x y:SpaceModel)(ρ a:ℝ)(ρp:0<ρ)(ap:0<a):
    let P:=restScaledAnnularMap x ρ
    let w:=fun z=>a⁻¹*restScaledAnnularCentered v x ρ z
    let c:=ρ/a
    let A:=fun z i=>actualOuterNativePressureRow (γ z) (Λ z) (σ z) (θ z)
      (fun j=>normCutSpatialPartial v z j) i
    let A':=fun z i=>actualOuterNativePressureRow (γ (P z)) (Λ (P z)/c) (σ (P z)) (c • θ (P z))
      (fun j=>normCutSpatialPartial w z j) i
    ContDiffAt ℝ 2 v (P y)→
    (∀ᶠ z in 𝓝 (P y),DifferentiableAt ℝ v z)→
    (∀i,DifferentiableAt ℝ (fun z=>A z i) (P y))→
    (∀i,normCutSpatialPartial w y i=c*normCutSpatialPartial v (P y) i) ∧
    (∀i j,graphCoreHessian w y i j=(ρ*c)*graphCoreHessian v (P y) i j) ∧
    ((∑i:Ix3,normCutSpatialPartial (fun z=>A' z i) y i)=
      ρ*c*(∑i:Ix3,normCutSpatialPartial (fun z=>A z i) (P y) i)):=by
  intro P w c A A' vS vNear aD
  have cp:0<c:=div_pos ρp ap
  have Pd(z:SpaceModel):HasFDerivAt P _ z:=rest_actual_scaled_annular_map_hasFDerivAt x z ρ
  have rise(z:SpaceModel)(hz:DifferentiableAt ℝ v (P z))(i:Ix3):
      normCutSpatialPartial w z i=c*normCutSpatialPartial v (P z) i:=by
    have cd:DifferentiableAt ℝ (restScaledAnnularCentered v x ρ) z:=
      ((hz.hasFDerivAt.comp z (Pd z)).sub (hasFDerivAt_const (v x) z)).differentiableAt
    have d: fderiv ℝ w z=a⁻¹ • fderiv ℝ (restScaledAnnularCentered v x ρ) z:=
      (cd.hasFDerivAt.const_mul a⁻¹).fderiv
    unfold normCutSpatialPartial
    rw [d,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have hm:=rest_actual_scaled_annular_direction v x z (endUnitAxis i) ρ hz
    change fderiv ℝ (restScaledAnnularCentered v x ρ) z (endUnitAxis i)=
      ρ*fderiv ℝ v (P z) (endUnitAxis i) at hm
    rw [hm]
    dsimp only [c]
    ring
  have n:∀ᶠ z in 𝓝 y,DifferentiableAt ℝ v (P z):=(Pd y).continuousAt vNear
  have zeroEq(i:Ix3):(fun z=>A' z i)=ᶠ[𝓝 y](fun z=>c*A (P z) i):=by
    filter_upwards [n] with z hz
    have slope:(fun j=>normCutSpatialPartial w z j)=c • (fun j=>normCutSpatialPartial v (P z) j):=
      funext (rise z hz)
    change actualOuterNativePressureRow (γ (P z)) (Λ (P z)/c) (σ (P z)) (c • θ (P z))
      (fun j=>normCutSpatialPartial w z j) i=_
    rw [slope]
    exact (c30rTod5_the_same_native_pressure_norm_is_unchanged_and_current_scales_by_the_actual_amplitude_ratio
      (γ (P z)) (Λ (P z)) (σ (P z)) c cp.ne' (θ (P z)) (fun j=>normCutSpatialPartial v (P z) j)).2 i
  refine ⟨rise y (vS.differentiableAt (by norm_num)),fun i j=>?_,?_⟩
  · have D:∀ᶠ z in 𝓝 y,graphDir (endUnitAxis j) w z=c*graphDir (endUnitAxis j) v (P z):=
      n.mono (fun z hz=>rise z hz j)
    have diff:DifferentiableAt ℝ (graphDir (endUnitAxis j) v) (P y):=
      ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis j)).differentiableAt.comp (P y)
        ((vS.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero))
    have dj:HasFDerivAt (fun z=>c*graphDir (endUnitAxis j) v (P z)) _ y:=
      (diff.hasFDerivAt.comp y (Pd y)).const_mul c
    change fderiv ℝ (graphDir (endUnitAxis j) w) y (endUnitAxis i)=
      (ρ*c)*fderiv ℝ (graphDir (endUnitAxis j) v) (P y) (endUnitAxis i)
    have dz:(fun z=>graphDir (endUnitAxis j) w z)=ᶠ[𝓝 y](fun z=>c*graphDir (endUnitAxis j) v (P z)):=
      D
    rw [dz.fderiv_eq,dj.fderiv]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h:=((aD i).hasFDerivAt.comp y (Pd y)).const_mul c
    change HasFDerivAt (fun z=>c*A (P z) i) _ y at h
    unfold normCutSpatialPartial
    rw [(zeroEq i).fderiv_eq,h.fderiv]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
    ring

#print axioms c30rTod5_the_same_native_pressure_norm_is_unchanged_and_current_scales_by_the_actual_amplitude_ratio
#print axioms c30rTod5_the_true_cartesian_annulus_and_the_actual_height_amplitude_read_the_same_pressure_equation_with_both_jet_scales
end
end EMClassification.Tod4

