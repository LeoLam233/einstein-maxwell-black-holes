import integration_tod3.SpinActualTheSameOriginalHalfAndItsPhysicalReflectionGiveTheZeroDefectWithOnlyTheOriginalEndPrices

/-!
The same physical scalar curvature which supplies the Dirac estimates
already gives the electric bound needed before the rotating round model.
After zero defect the actual switched rotation vector is zero in every
real chart and the exact Gauss identity becomes R=2 |E₂|².
This does not use electric parallelism or a bound in a different old
spacetime gauge.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinRigidity
  SpatialChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_the_original_intrinsic_divergence_vanishes_if_its_true_vector_is_zero_at_every_own_chart_center
    (Z : RestActualSpatialDivergenceField A)
    (zero : ∀ x,Z.vector x (A.chart x x)=0) :
    ∀ x,Z.divergence x=0 := by
  have off (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) : Z.vector p y=0 := by
    let x := (A.chart p).symm y
    have h := Z.changes x p x ⟨A.memSource x,(A.chart p).map_target hy⟩
    rw [zero x,map_zero,show A.chart p x=y from (A.chart p).right_inv hy] at h
    exact h.symm
  intro x
  let y := A.chart x x
  have yt : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
  let ρ := actualHorizontalChartDensity (A.metric x)
  have price : 0<ρ y := Real.sqrt_pos.2 (A.metricPositive x y yt)
  have h := Z.actual_div x y yt
  change (∑ i : Ix3,normCutSpatialPartial (fun z=>ρ z*Z.vector x z i) y i)=
    ρ y*Z.divergence ((A.chart x).symm y) at h
  have each (i : Ix3) : normCutSpatialPartial (fun z=>ρ z*Z.vector x z i) y i=0 := by
    have germ : (fun z=>ρ z*Z.vector x z i)=ᶠ[𝓝 y](fun _ : SpaceModel=>(0:ℝ)) := by
      filter_upwards [(A.chart x).open_target.eventually_mem yt] with z hz
      rw [off x z hz]
      simp
    have hd : HasFDerivAt (fun _ : SpaceModel=>(0:ℝ)) (0:SpaceModel→L[ℝ]ℝ) y :=
      hasFDerivAt_const (𝕜:=ℝ) _ _
    simp only [normCutSpatialPartial,germ.fderiv_eq,hd.fderiv,_root_.zero_apply]
  simp only [each,Finset.sum_const_zero] at h
  have eq : (A.chart x).symm y=x := (A.chart x).left_inv (A.memSource x)
  rw [eq] at h
  exact (mul_eq_zero.mp h.symm).resolve_left price.ne'

theorem ActualUnreflectedPhysicalPairedGeometry.actual_the_original_zero_defect_gives_exactly_twice_its_native_electric_square_as_its_own_intrinsic_scalar
    {t R : M→ℝ} {E Z : RestActualSpatialDivergenceField A}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (zero : ∀ x,defectQuadratic (G.S x)=0) :
    (∀ x,Z.divergence x=0) ∧ ∀ x,sq3 (G.fE x)=R x/2 := by
  have fld (x : M) := actual_same_paired_defect_zero_erases_original_fields _ (zero x)
  have zn (x : M) : (Z.vector x (A.chart x x)).ofLp=(0:V3) := by
    have h := G.rotation x
    have z : cross3 (G.X x) (0:V3)=0 := by
      ext i
      fin_cases i <;> simp [cross3]
    rw [(fld x).2.2.2.1,z,Matrix.mulVec_zero] at h
    exact h
  have z0 (x : M) : Z.vector x (A.chart x x)=0 := by
    apply PiLp.ext
    intro i
    exact congrFun (zn x) i
  have zd := actual_the_original_intrinsic_divergence_vanishes_if_its_true_vector_is_zero_at_every_own_chart_center Z z0
  refine ⟨zd,fun x=>?_⟩
  obtain ⟨k,e,b,c,m⟩ := fld x
  have h := G.GaussSame x
  unfold halfScalarCurvature at h
  rw [k,e,b,c,m,zd x] at h
  simpa [sq3,dot3] using h

theorem ActualUnreflectedPhysicalPairedGeometry.actual_after_zero_defect_every_bound_on_its_already_measured_scalar_gives_the_electric_budget_on_the_same_original_half
    {t R : M→ℝ} {E Z : RestActualSpatialDivergenceField A}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (zero : ∀ x,defectQuadratic (G.S x)=0)
    (B : ℝ) (B₀ : 0≤B) (cap : ∀ x,|R x|≤B) :
    ∃ b : ℝ,0≤b ∧ ∀ x,sq3 (G.fE x)≤b := by
  have e := (G.actual_the_original_zero_defect_gives_exactly_twice_its_native_electric_square_as_its_own_intrinsic_scalar zero).2
  refine ⟨B/2,div_nonneg B₀ (by norm_num),fun x=>?_⟩
  rw [e x]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans (cap x)) (by norm_num)

#print axioms actual_the_original_intrinsic_divergence_vanishes_if_its_true_vector_is_zero_at_every_own_chart_center
#print axioms ActualUnreflectedPhysicalPairedGeometry.actual_the_original_zero_defect_gives_exactly_twice_its_native_electric_square_as_its_own_intrinsic_scalar
#print axioms ActualUnreflectedPhysicalPairedGeometry.actual_after_zero_defect_every_bound_on_its_already_measured_scalar_gives_the_electric_budget_on_the_same_original_half
end
end EMClassification.Tod3.SpinEnd
