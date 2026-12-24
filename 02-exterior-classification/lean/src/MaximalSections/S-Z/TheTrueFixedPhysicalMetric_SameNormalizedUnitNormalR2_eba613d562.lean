import TOD4_GRAPH_ACTUAL_NATIVE_MAXIMAL_TRACE_RECHART

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_actual_nonzero_constant_rescaled_matrix_has_literal_inverse
    {d:Type*}[Fintype d][DecidableEq d] (B:Matrix d d ℝ) (c:ℝ)
    (cp:c≠0)(hb:IsUnit B.det): (c • B)⁻¹=c⁻¹ • B⁻¹:=by
  have v:IsUnit (c • B).det:=by
    rw [Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ cp)).mul hb
  have u:(c • B)*(c⁻¹ • B⁻¹)=1:=by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ cp,one_smul,Matrix.mul_nonsing_inv _ hb]
  calc
    _=(c • B)⁻¹*((c • B)*(c⁻¹ • B⁻¹)):=by rw [u,Matrix.mul_one]
    _=_:=by rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ v,Matrix.one_mul]

private theorem c30rTod5_actual_constant_normalization_keeps_all_original_christoffel_slots
    (G:Cov2)(x:SpaceTimeModel)(c:ℝ)(cp:c≠0)(gd:IsUnit (G x).det)
    (gs:MetricJetAt G x) :
    chartGamma (fun y=>c • G y) x=chartGamma G x:=by
  let H:Cov2:=fun y=>c • G y
  have D(i j k:Ix4):chartPartial (fun y=>H y i j) x k=c*chartPartial (fun y=>G y i j) x k:=by
    unfold chartPartial
    change fderiv ℝ (fun y=>c*G y i j) x (eAxis k)=_
    rw [((gs i j).hasFDerivAt.const_mul c).fderiv]
    rfl
  have hi:(H x)⁻¹=c⁻¹ • (G x)⁻¹:=
    c30rTod5_actual_nonzero_constant_rescaled_matrix_has_literal_inverse (G x) c cp gd
  have K(a i j:Ix4):christoffel H x a i j=christoffel G x a i j:=by
    unfold christoffel
    rw [hi]
    simp only [Matrix.smul_apply,smul_eq_mul,D]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    field_simp [cp] <;> ring
  unfold chartGamma
  exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by
    change christoffel H x a i j • _=_
    rw [K])))

private theorem c30rTod5_the_bilinear_metric_reads_its_literal_constant_factor_as_a_scalar
    (G:Cov2)(c:ℝ)(x u v:SpaceTimeModel):
    chartB (fun z=>c • G z) x u v=c*chartB G x u v:=by
  simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Changing from the true physical metric to its positive
constant-annular normalization does not change the ambient
connection or the same physical maximality. The lapse normal
is divided by the geometric length scale, and the full
maximal trace changes by precisely its inverse. -/
theorem c30rTod5_the_actual_annular_metric_normalization_preserves_its_original_maximal_gauge_and_unit_normal
    (G:Cov2)(j n:SpaceModel→SpaceTimeModel)(x:SpaceModel)(a:ℝ)(ap:0<a)
    (gd:IsUnit (G (j x)).det)(gs:MetricJetAt G (j x))
    (hd:IsUnit (actualGraphImmersionNativeH G j x).det) :
    let G':Cov2:=fun z=>a^2 • G z
    let n':=fun z=>a⁻¹ • n z
    chartB G' (j x) (n' x) (n' x)=chartB G (j x) (n x) (n x) ∧
    (∀v,chartB G' (j x) (n' x) (fderiv ℝ j x v)=a*chartB G (j x) (n x) (fderiv ℝ j x v)) ∧
    actualGraphImmersionMaximalGauge G' j n' x=a⁻¹*actualGraphImmersionMaximalGauge G j n x:=by
  intro G' n'
  have aa:a^2≠0:=(sq_pos_of_pos ap).ne'
  have p(u v:SpaceTimeModel):chartB G' (j x) u v=a^2*chartB G (j x) u v:=
    c30rTod5_the_bilinear_metric_reads_its_literal_constant_factor_as_a_scalar G (a^2) (j x) u v
  have C:chartGamma G' (j x)=chartGamma G (j x):=
    c30rTod5_actual_constant_normalization_keeps_all_original_christoffel_slots G (j x) (a^2) aa gd gs
  have J:immersionSecond G' j x=immersionSecond G j x:=by unfold immersionSecond;rw [C]
  have h:actualGraphImmersionNativeH G' j x=a^2 • actualGraphImmersionNativeH G j x:=by
    ext i l
    unfold actualGraphImmersionNativeH immersionMetric
    rw [p]
    rfl
  have k:actualGraphImmersionNativeK G' j n' x=a • actualGraphImmersionNativeK G j n x:=by
    ext i l
    change -chartB G' (j x) (n' x) (immersionSecond G' j x (endUnitAxis i) (endUnitAxis l))=
      a*(-chartB G (j x) (n x) (immersionSecond G j x (endUnitAxis i) (endUnitAxis l)))
    rw [p,J]
    simp only [n',map_smul,ContinuousLinearMap.smul_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp [ap.ne'] <;> ring
  refine ⟨?_,fun v=>?_,?_⟩
  · rw [p]
    simp only [n',map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp [ap.ne'] <;> ring
  · rw [p]
    simp only [n',map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp [ap.ne'] <;> ring
  · unfold actualGraphImmersionMaximalGauge
    rw [h,k,c30rTod5_actual_nonzero_constant_rescaled_matrix_has_literal_inverse _ _ aa hd]
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    field_simp [ap.ne'] <;> ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_annular_metric_normalization_preserves_its_original_maximal_gauge_and_unit_normal
