import C30RSeatSpin.OriginalPhysicalTheSameTrueScaledAmbientMaxwellKomarAndStationaryRowsPayBothFinalHorizontalFluxFormsAndShiftR4
import integration_tod3.RestActualPhysicalGraphNativeMetricPositive

/-! Restrict the true clock-free s=0 rank transform to the same positive
spatial plane of the limiting cylinder. The limiting stationary vector
belongs to that very plane. A rank-one correction can lower the metric
only along this vector, and its exact lower factor is q⁻². Apply this to
the actual three written spatial columns, not to a copied angular
metric or to the vanishing Killing lapse. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 RestHarmonic SpinClifford StationaryRicci ChartCovariance Recovery
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel

def nativeOriginalEndCylinderRankForm (G : ChartBilinear) (T : E) (D : ℝ) : ChartBilinear :=
  D • (G - ((2+G T T)/(1+G T T)^2) • ((G T).smulRight (G T)))

theorem the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression
    (G : ChartBilinear) (T : E) (D : ℝ) (u v : E) :
    nativeOriginalEndCylinderRankForm G T D u v=D*(G u v-((2+G T T)/(1+G T T)^2)*G T u*G T v) := by
  simp only [nativeOriginalEndCylinderRankForm,_root_.smul_apply,_root_.sub_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

private theorem physical_model_columns_quadratic
    (G : ChartBilinear) (J : W→L[ℝ]E) (v : Tangent) :
    spinPhysicalQuadratic (fun i j=>G (J (endUnitAxis i)) (J (endUnitAxis j))) v =
      G (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 v)) := by
  let w : W := WithLp.toLp 2 v
  let V : Ix3→E := fun i=>v i • J (endUnitAxis i)
  have jv : J w=∑i:Ix3,V i := by
    calc
      _=J (∑i:Ix3,v i • endUnitAxis i) := congrArg J (sum_smul_endUnitAxis w).symm
      _=_ := by simp only [map_sum,map_smul,V]
  change spinPhysicalQuadratic _ v=G (J w) (J w)
  rw [jv]
  unfold spinPhysicalQuadratic
  have H : G (∑i:Ix3,V i)=∑i:Ix3,G (V i) := map_sum G V Finset.univ
  rw [H,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change (∑j:Ix3,G (J (endUnitAxis i)) (J (endUnitAxis j))*v i*v j)=G (v i • J (endUnitAxis i)) (∑j:Ix3,V j)
  rw [map_smul,_root_.smul_apply,map_sum,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change G (J (endUnitAxis i)) (J (endUnitAxis j))*v i*v j=
    v i*G (J (endUnitAxis i)) (v j • J (endUnitAxis j))
  rw [map_smul,smul_eq_mul]
  ring

theorem the_identical_positive_physical_spatial_end_plane_and_its_tangent_stationary_column_have_a_positive_horizontal_cylinder_with_the_exact_rank_one_lower_factor
    (G : ChartBilinear) (J : W→L[ℝ]E) (Y : W) (D : ℝ) (D₀ : 0<D)
    (sym : ∀u v : W,G (J u) (J v)=G (J v) (J u))
    (pos : ∀u : W,u≠0→0<G (J u) (J u)) :
    let T := J Y
    let q := 1+G T T
    let R := nativeOriginalEndCylinderRankForm G T D
    let h : Matrix Ix3 Ix3 ℝ := fun i j=>R (J (endUnitAxis i)) (J (endUnitAxis j))
    (∀v : W,D*G (J v) (J v)/q^2≤R (J v) (J v)) ∧ h.transpose=h ∧ 0<h.det := by
  intro T q R h
  let a := G T T
  have apos : 0≤a := by
    by_cases e : Y=0
    · change 0≤G (J Y) (J Y)
      simp [e]
    · exact (pos Y e).le
  have qp : 0<q := by change 0<1+a;linarith
  let cost := (2+a)/q^2
  have co : 0≤cost := by unfold cost;positivity
  have sch (v : W) : (G T (J v))^2≤a*G (J v) (J v) := by
    by_cases y0 : Y=0
    · change (G (J Y) (J v))^2≤G (J Y) (J Y)*G (J v) (J v)
      simp [y0]
    · have ap : 0<a := pos Y y0
      let b := G T (J v)
      let w := a • v-b • Y
      have gl : 0≤G (J w) (J w) := by
        by_cases h : w=0
        · simp [h]
        · exact (pos w h).le
      have expand : G (J w) (J w)=a*(a*G (J v) (J v)-b^2) := by
        have rr : G (J v) T=b := sym v Y
        unfold w
        simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
        change a*(a*G (J v) (J v)-b*G T (J v))-b*(a*G (J v) T-b*G T T)=_
        rw [rr]
        change a*(a*G (J v) (J v)-b*b)-b*(a*b-b*a)=_
        ring
      rw [expand] at gl
      by_contra! neg
      have nv : a*G (J v) (J v)-b^2<0 := sub_neg.mpr neg
      exact (not_lt_of_ge gl) (mul_neg_of_pos_of_neg ap nv)
  have exact_rank (u v : W) :
      R (J u) (J v)=D*(G (J u) (J v)-cost*G T (J u)*G T (J v)) :=
    the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression G T D (J u) (J v)
  have lb (v : W) : D*G (J v) (J v)/q^2≤R (J v) (J v) := by
    rw [exact_rank]
    have e : D*G (J v) (J v)/q^2=D*(G (J v) (J v)-cost*(a*G (J v) (J v))) := by
      unfold cost
      field_simp [qp.ne']
      change G (J v) (J v)=G (J v) (J v)*((1+a)^2-a*(2+a))
      ring
    rw [e]
    have s := mul_le_mul_of_nonneg_left (sch v) co
    apply mul_le_mul_of_nonneg_left _ D₀.le
    nlinarith only [s]
  have matrixSym (i j : Ix3) : h i j=h j i := by
    change R (J (endUnitAxis i)) (J (endUnitAxis j))=R (J (endUnitAxis j)) (J (endUnitAxis i))
    rw [exact_rank,exact_rank,sym (endUnitAxis i) (endUnitAxis j)]
    ring
  have matrixPos (v : Tangent) (hv : v≠0) : 0<spinPhysicalQuadratic h v := by
    let u : W := WithLp.toLp 2 v
    have u0 : u≠0 := fun h=>hv (funext (fun i=>congrArg (fun z : W=>z i) h))
    have pp : 0<D*G (J u) (J u)/q^2 := div_pos (mul_pos D₀ (pos u u0)) (pow_pos qp _)
    exact (physical_model_columns_quadratic R J v).symm ▸ (pp.trans_le (lb u))
  obtain ⟨frame,det⟩ := actual_spin_coframe_gram_positive h matrixSym matrixPos
  refine ⟨lb,by ext i j;exact matrixSym j i,?_⟩
  rw [←frame,Matrix.det_mul,Matrix.det_transpose]
  exact mul_pos det det

#print axioms the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression
#print axioms the_identical_positive_physical_spatial_end_plane_and_its_tangent_stationary_column_have_a_positive_horizontal_cylinder_with_the_exact_rank_one_lower_factor

end
end EMClassification.Tod3.C30RSeatFlux
