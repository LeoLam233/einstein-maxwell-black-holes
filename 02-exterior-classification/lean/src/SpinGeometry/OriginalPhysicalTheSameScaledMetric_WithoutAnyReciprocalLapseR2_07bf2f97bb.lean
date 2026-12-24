import C30RSeatSpin.OriginalPhysicalTheSameCylindricalCovariantRowsComputeBothOriginalGaussCurrentPairingsInEveryGenuineScaledChartR2
import C30RSeatSpin.OriginalPhysicalTheTrueScaledCylindersPayTheirActualLogarithmicJetAndSameVolumeSlabWithoutAddingToTheGaussAtlasR2

/-! On the true scaled cylinder the reciprocal volume density is paid
by the inverse of the same induced metric. The two physical current
bounds therefore require no reciprocal Killing lapse, no limiting
angular normal and no additional electric or curvature field. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix Tod4 SpinClifford RestHarmonic
open scoped Topology BigOperators Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

private theorem the_three_physical_metric_entries_bound_their_same_determinant
    (h : SpinRealMatrix) (B : ℝ) (Bn : 0≤B) (b : ∀i j,|h i j|≤B) :
    |h.det|≤6*B^3 := by
  have m (x y z : ℝ) (hx : |x|≤B) (hy : |y|≤B) (hz : |z|≤B) :
      |x*y*z|≤B^3 := by
    rw [abs_mul,abs_mul,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) Bn) hz (abs_nonneg _) (mul_nonneg Bn Bn)
  rw [Matrix.det_fin_three]
  have a := m _ _ _ (b 0 0) (b 1 1) (b 2 2)
  have c := m _ _ _ (b 0 0) (b 1 2) (b 2 1)
  have d := m _ _ _ (b 0 1) (b 1 0) (b 2 2)
  have e := m _ _ _ (b 0 1) (b 1 2) (b 2 0)
  have f := m _ _ _ (b 0 2) (b 1 0) (b 2 1)
  have g := m _ _ _ (b 0 2) (b 1 1) (b 2 0)
  have s₂ := (abs_sub _ _).trans (add_le_add a c)
  have s₃ := (abs_sub _ _).trans (add_le_add s₂ d)
  have s₄ := (abs_add_le _ _).trans (add_le_add s₃ e)
  have s₅ := (abs_add_le _ _).trans (add_le_add s₄ f)
  exact (abs_sub _ _).trans ((add_le_add s₅ g).trans_eq (by ring))

theorem the_same_scaled_metric_controls_its_actual_determinant_density_above_and_below_from_its_own_direct_and_inverse_entries
    (h : SpinRealMatrix) (A G : ℝ) (An : 0≤A) (Gp : 0<G) (hpos : 0<h.det)
    (H : ∀i j,|h i j|≤A) (Hinv : ∀i j,|h⁻¹ i j|≤G) :
    Real.sqrt ((6*G^3)⁻¹)≤Real.sqrt h.det ∧ Real.sqrt h.det≤Real.sqrt (6*A^3) := by
  have K : 0<6*G^3 := mul_pos (by norm_num) (pow_pos Gp 3)
  have d : h.det*(h⁻¹).det=1 := by
    rw [←Matrix.det_mul,Matrix.mul_nonsing_inv h (isUnit_iff_ne_zero.mpr hpos.ne'),Matrix.det_one]
  have cap : (h⁻¹).det≤6*G^3 := (le_abs_self _).trans
    (the_three_physical_metric_entries_bound_their_same_determinant h⁻¹ G Gp.le Hinv)
  have dlow : 1≤h.det*(6*G^3) := d.symm.le.trans (mul_le_mul_of_nonneg_left cap hpos.le)
  have hlow : (6*G^3)⁻¹≤h.det := by
    rw [←one_div,div_le_iff₀ K]
    exact dlow
  exact ⟨Real.sqrt_le_sqrt hlow,
    Real.sqrt_le_sqrt ((le_abs_self _).trans
      (the_three_physical_metric_entries_bound_their_same_determinant h A An H))⟩

private theorem three_written_vector_entries_control_their_absolute_contraction
    (u v : Tangent) (A B : ℝ) (hu : ∀i,|u i|≤A) (hv : ∀i,|v i|≤B) :
    |∑i : Ix3,u i*v i|≤3*A*B := by
  have ap : 0≤A := (abs_nonneg _).trans (hu 0)
  calc
    _≤∑i : Ix3,|u i*v i| := Finset.abs_sum_le_sum_abs _ _
    _≤∑_i : Ix3,A*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hu i) (hv i) (abs_nonneg _) ap
    _=_ := by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem the_two_same_original_Gauss_currents_are_uniformly_bounded_on_the_true_scaled_logarithmic_depth_by_its_physical_covariant_rows
    (e : OpenPartialHomeomorph M SpaceModel) (x : M) (xe : x∈e.source)
    (φ : M→ℝ) (df : DifferentiableAt ℝ (φ ∘ (A.chart x).symm) (A.chart x x))
    (sf : DifferentiableAt ℝ (A.chart x ∘ e.symm) (e x))
    (E Z : RestActualSpatialDivergenceField A)
    (B Ω B' Ω' h' : SpinRealMatrix) (b b' : Tangent) (ε₀ : ℝ)
    (εb : |ε₀|≤1) (alt : ∀i j,B i j= -B j i) (hpos : 0<h'.det)
    (W : Set SpaceModel) (Wo : IsOpen W) (inW : e x∈W)
    (u a : ℝ) (up : 0<u) (ap : 0<a) (ax : a≤e x 0)
    (logread : EqOn (φ ∘ e.symm) (fun y=>-Real.log (u*y 0)) W)
    (H G M₀ O₀ X₀ : ℝ) (Hn : 0≤H) (Gp : 0<G)
    (hcap : ∀i j,|h' i j|≤H) (inv : ∀i j,|h'⁻¹ i j|≤G)
    (Bcap : ∀i j,|B' i j|≤M₀) (Ocap : ∀i j,|Ω' i j|≤O₀) (bcap : ∀i,|b' i|≤X₀) :
    let h := A.metric x (A.chart x x)
    let J := actualSpatialTransferMatrix (fderiv ℝ (A.chart x ∘ e.symm) (e x))
    h'=J.transpose*h*J → B'=J.transpose*B*J → Ω'=J.transpose*Ω*J → b'=J.transpose.mulVec b →
    (∀i,E.vector x (A.chart x x) i=ε₀*restActualSpatialCyclicDensity B i/Real.sqrt h.det) →
    (∀i,Z.vector x (A.chart x x) i=(h⁻¹.mulVec (Ω.mulVec (h⁻¹.mulVec b))) i) →
    |E.pairing φ x|≤3*a⁻¹*(M₀/Real.sqrt ((6*G^3)⁻¹)) ∧
    |Z.pairing φ x|≤3*a⁻¹*(27*G^2*O₀*X₀) ∧
    Real.sqrt h'.det≤Real.sqrt (6*H^3) := by
  intro h J hEq bEq oEq sEq eRow zRow
  obtain ⟨ε,εa,_,eEq,zEq⟩ :=
    the_same_physical_Maxwell_density_and_twice_raised_curvature_pair_with_the_original_depth_in_any_genuine_scaled_coordinates
      e x xe φ df sf E Z B Ω B' Ω' h' b b' ε₀ εb alt hpos hEq bEq oEq sEq eRow zRow
  have dcap := the_actual_logarithmic_depth_uses_only_one_bounded_radial_derivative_on_the_true_fixed_ratio_annulus
    (φ ∘ e.symm) W Wo (e x) inW u a up ap ax logread
  let dz := normCutSpatialPartial (φ ∘ e.symm) (e x)
  let ρ := Real.sqrt h'.det
  let κ := Real.sqrt ((6*G^3)⁻¹)
  have κp : 0<κ := Real.sqrt_pos.mpr (inv_pos.mpr (mul_pos (by norm_num) (pow_pos Gp 3)))
  obtain ⟨low,high⟩ :=
    the_same_scaled_metric_controls_its_actual_determinant_density_above_and_below_from_its_own_direct_and_inverse_entries
      h' H G Hn Gp hpos hcap inv
  have ρp : 0<ρ := κp.trans_le low
  have Mn : 0≤M₀ := (abs_nonneg _).trans (Bcap 0 0)
  let Ev : Tangent := fun i=>ε*restActualSpatialCyclicDensity B' i/ρ
  have Ec (i : Ix3) : |Ev i|≤M₀/κ := by
    have Bv : |restActualSpatialCyclicDensity B' i|≤M₀ := Bcap _ _
    change |ε*restActualSpatialCyclicDensity B' i/ρ|≤M₀/κ
    rw [abs_div,abs_mul,abs_of_pos ρp]
    calc
      _≤(1*M₀)/ρ := div_le_div_of_nonneg_right
        (mul_le_mul εa Bv (abs_nonneg _) zero_le_one) ρp.le
      _≤_ := by rw [one_mul];exact div_le_div_of_nonneg_left Mn κp low
  have Xc (i : Ix3) : |(h'⁻¹.mulVec b') i|≤3*G*X₀ := by
    rw [Matrix.mulVec_apply]
    exact three_written_vector_entries_control_their_absolute_contraction _ _ G X₀ (inv i) bcap
  have Oc (i : Ix3) : |(Ω'.mulVec (h'⁻¹.mulVec b')) i|≤3*O₀*(3*G*X₀) := by
    rw [Matrix.mulVec_apply]
    exact three_written_vector_entries_control_their_absolute_contraction _ _ O₀ (3*G*X₀) (Ocap i) Xc
  let Zv : Tangent := h'⁻¹.mulVec (Ω'.mulVec (h'⁻¹.mulVec b'))
  have Zc (i : Ix3) : |Zv i|≤27*G^2*O₀*X₀ := by
    change |(h'⁻¹.mulVec (Ω'.mulVec (h'⁻¹.mulVec b'))) i|≤_
    rw [Matrix.mulVec_apply]
    exact (three_written_vector_entries_control_their_absolute_contraction
      _ _ G (3*O₀*(3*G*X₀)) (inv i) Oc).trans_eq (by ring)
  refine ⟨?_,?_,high⟩
  · rw [eEq]
    exact three_written_vector_entries_control_their_absolute_contraction dz Ev a⁻¹ (M₀/κ) dcap Ec
  · rw [zEq]
    exact three_written_vector_entries_control_their_absolute_contraction dz Zv a⁻¹ _ dcap Zc

#print axioms the_same_scaled_metric_controls_its_actual_determinant_density_above_and_below_from_its_own_direct_and_inverse_entries
#print axioms the_two_same_original_Gauss_currents_are_uniformly_bounded_on_the_true_scaled_logarithmic_depth_by_its_physical_covariant_rows
end
end EMClassification.Tod3.C30RSeatFlux
