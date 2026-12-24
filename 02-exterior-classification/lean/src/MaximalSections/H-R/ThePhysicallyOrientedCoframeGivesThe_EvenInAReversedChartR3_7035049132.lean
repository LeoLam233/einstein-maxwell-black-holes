
import TOD4_HORIZONTAL_HODGE_DENSITY_FRAME_R4
import TOD4_HORIZONTAL_ACTUAL_INTRINSIC_DENSITY_DIVERGENCE_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.PairedGeometry
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false

/-- A spatially reversed chart still measures the same physical flux:
the determinant of its true oriented coframe is the signed density.
The arbitrary positive density convention may not be substituted in
the cyclic component formula before its sign has been accounted for. -/
theorem c30rTod5_actual_signed_coframe_reads_the_same_horizontal_Maxwell_fields_and_curvature
    (J h : Matrix Ix3 Ix3 ℝ) (E B c : V3) (F G Ω : Matrix Ix3 Ix3 ℝ) (hJ : IsUnit J.det)
    (gram : h=J.transpose*J)
    (r : F=J.transpose*(-horizontalVolumeMatrix B)*J)
    (i : G=J.transpose*horizontalVolumeMatrix E*J)
    (o : Ω=J.transpose*horizontalVolumeMatrix c*J) :
    Real.sqrt h.det=|J.det| ∧
    F= -(J.det • horizontalVolumeMatrix (J⁻¹ *ᵥ B)) ∧
    G= J.det • horizontalVolumeMatrix (J⁻¹ *ᵥ E) ∧
    Ω= J.det • horizontalVolumeMatrix (J⁻¹ *ᵥ c) := by
  have back (u : V3) : J *ᵥ (J⁻¹ *ᵥ u)=u := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv J hJ,Matrix.one_mulVec]
  have vol (u : V3) : J.transpose*horizontalVolumeMatrix u*J =
      J.det • horizontalVolumeMatrix (J⁻¹ *ᵥ u) := by
    simpa only [back] using horizontalCurvature_volume_natural J (J⁻¹ *ᵥ u)
  refine ⟨?_,?_,?_,?_⟩
  · rw [gram,Matrix.det_mul,Matrix.det_transpose,←pow_two,Real.sqrt_sq_eq_abs]
  · rw [r,Matrix.mul_neg,Matrix.neg_mul,vol]
  · rw [i,vol]
  · rw [o,vol]

/-- The fixed local choice of sign of the actual oriented volume
cancels once between the numerator and denominator of divergence.
One is not differentiating a possibly changing sign selected
independently at each point. -/
theorem c30rTod5_a_real_signed_native_density_germ_has_exactly_the_intrinsic_divergence
    (h : SpatialCov2) (V : SpaceModel→Ix3→ℝ) (x : SpaceModel)
    (ρs : SpaceModel→ℝ) (κ : ℝ) (κ0 : κ≠0)
    (pos : 0<(h x).det)
    (hd : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x)
    (hs : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (dv : ∀ i,DifferentiableAt ℝ (fun y=>V y i) x)
    (same : ρs =ᶠ[𝓝 x] fun y=>κ*actualHorizontalChartDensity h y) :
    horizontalDensitizedDivergence ρs V x=actualHorizontalIntrinsicDivergence h V x := by
  let ρ := actualHorizontalChartDensity h
  have pρ : 0<ρ x := Real.sqrt_pos.mpr pos
  have r₀ : ρs x=κ*ρ x := same.self_of_nhds
  have term (i : Ix3) :
      fderiv ℝ (fun y=>ρs y*V y i) x (horizontalSpatialAxis i) =
        κ*fderiv ℝ (fun y=>ρ y*V y i) x (horizontalSpatialAxis i) := by
    have dρ : DifferentiableAt ℝ ρ x :=
      (actualHorizontal_density_chart_partial h x i pos hd).1
    have g : (fun y=>ρs y*V y i)=ᶠ[𝓝 x] fun y=>κ*(ρ y*V y i) :=
      same.mono (fun y h=>by change ρs y*V y i=_
                             rw [h]; ring)
    have df : DifferentiableAt ℝ (fun y=>ρ y*V y i) x := by
      have hh := dρ.mul (dv i)
      change DifferentiableAt ℝ (fun y=>ρ y*V y i) x at hh
      exact hh
    have dfκ := (df.hasFDerivAt.const_mul κ).fderiv
    change fderiv ℝ (fun y=>κ*(ρ y*V y i)) x = _ at dfκ
    rw [g.fderiv_eq,dfκ]
    rfl
  change (∑ i : Ix3,fderiv ℝ (fun y=>ρs y*V y i) x (horizontalSpatialAxis i))/ρs x=_
  simp only [term,←Finset.mul_sum]
  rw [r₀,actualHorizontal_density_divergence_true h V x pos hd hs dv]
  field_simp [κ0,pρ.ne'] <;> ring

#print axioms c30rTod5_actual_signed_coframe_reads_the_same_horizontal_Maxwell_fields_and_curvature
#print axioms c30rTod5_a_real_signed_native_density_germ_has_exactly_the_intrinsic_divergence
end
end EMClassification.Tod4
