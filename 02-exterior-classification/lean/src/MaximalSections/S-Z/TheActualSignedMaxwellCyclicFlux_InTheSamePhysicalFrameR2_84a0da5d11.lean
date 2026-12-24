
import C30RTod5ThePhysicallyOrientedCoframeGivesTheSameIntrinsicDivergenceEvenInAReversedChartR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Tod3.PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

/-- Convert one genuinely differentiated native cyclic flux to the
intrinsic divergence used in contact. The same signed volume reads
both the physical field and the exact horizontal bracket; its
chart-orientation sign therefore cancels on the intrinsic side. -/
theorem c30rTod5_the_actual_signed_cyclic_Maxwell_flux_is_its_own_intrinsic_contact_divergence
    (h : SpatialCov2) (V W : SpaceModel→Ix3→ℝ) (x : SpaceModel)
    (ρs : SpaceModel→ℝ) (κ σ : ℝ) (κ0 : κ≠0) (σs : σ=1 ∨ σ= -1)
    (J : Matrix Ix3 Ix3 ℝ) (u c : V3) (Ω : Matrix Ix3 Ix3 ℝ) (hJ : IsUnit J.det)
    (atx : ρs x=J.det)
    (pos : 0<(h x).det)
    (hd : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x)
    (hs : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (dv : ∀ i,DifferentiableAt ℝ (fun y=>V y i) x)
    (density : ρs =ᶠ[𝓝 x] fun y=>κ*actualHorizontalChartDensity h y)
    (same : ∀ i,(fun y=>W y i)=ᶠ[𝓝 x] fun y=>σ*(ρs y*V y i))
    (curv : Ω=J.transpose*horizontalVolumeMatrix c*J)
    (flux : (∑ i : Ix3,fderiv ℝ (fun y=>W y i) x (horizontalSpatialAxis i)) =
      ∑ i : Ix3,Ω (horizontalCyclicFirst i) (horizontalCyclicSecond i)*u i) :
    actualHorizontalIntrinsicDivergence h V x=σ*dot3 c (J⁻¹.transpose *ᵥ u) := by
  let ρ := actualHorizontalChartDensity h
  let A := J⁻¹
  have d0 : ρs x≠0 := by rw [atx]; exact isUnit_iff_ne_zero.mp hJ
  have rρ : DifferentiableAt ℝ ρs x := by
    have m := (actualHorizontal_density_chart_partial h x 0 pos hd).1
    exact (m.const_mul κ).congr_of_eventuallyEq density
  have vd (i : Ix3) :
      fderiv ℝ (fun y=>W y i) x (horizontalSpatialAxis i) =
        σ*fderiv ℝ (fun y=>ρs y*V y i) x (horizontalSpatialAxis i) := by
    have dr : DifferentiableAt ℝ (fun y=>ρs y*V y i) x := by
      have D := rρ.mul (dv i)
      change DifferentiableAt ℝ (fun y=>ρs y*V y i) x at D
      exact D
    have h := (dr.hasFDerivAt.const_mul σ).fderiv
    change fderiv ℝ (fun y=>σ*(ρs y*V y i)) x=_ at h
    rw [(same i).fderiv_eq,h]
    rfl
  have raw := c30rTod5_a_real_signed_native_density_germ_has_exactly_the_intrinsic_divergence
    h V x ρs κ κ0 pos hd hs dv density
  have Num : (∑ i : Ix3,fderiv ℝ (fun y=>ρs y*V y i) x (horizontalSpatialAxis i)) =
      actualHorizontalIntrinsicDivergence h V x*ρs x := (div_eq_iff d0).mp raw
  have back : J *ᵥ (A *ᵥ c)=c := by
    rw [Matrix.mulVec_mulVec]
    change (J*J⁻¹) *ᵥ c=_
    rw [Matrix.mul_nonsing_inv J hJ,Matrix.one_mulVec]
  have M : Ω=ρs x • horizontalVolumeMatrix (A *ᵥ c) := by
    rw [curv,atx]
    simpa only [back] using horizontalCurvature_volume_natural J (A *ᵥ c)
  have rr (i : Ix3) : Ω (horizontalCyclicFirst i) (horizontalCyclicSecond i)=ρs x*(A *ᵥ c) i := by
    rw [M,Matrix.smul_apply,smul_eq_mul]
    fin_cases i <;> rfl
  have ip : (∑ i : Ix3,(A *ᵥ c) i*u i)=dot3 c (A.transpose *ᵥ u) := by
    have face : dot3 c (A.transpose *ᵥ u)=∑ i : Ix3,c i*(A.transpose *ᵥ u) i := by
      simp only [dot3,Fin.sum_univ_three] <;> ring
    rw [face]
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [show (∑ i : Ix3,Ω (horizontalCyclicFirst i) (horizontalCyclicSecond i)*u i) =
      ρs x*dot3 c (A.transpose *ᵥ u) by
        simp only [rr,mul_assoc,←Finset.mul_sum,ip]] at flux
  simp only [vd,←Finset.mul_sum,Num] at flux
  have cE : (σ*actualHorizontalIntrinsicDivergence h V x)*ρs x=
      dot3 c (A.transpose *ᵥ u)*ρs x := by
    linear_combination flux
  have e := mul_right_cancel₀ d0 cE
  rcases σs with s | s <;> rw [s] at e ⊢ <;> linarith only [e]

#print axioms c30rTod5_the_actual_signed_cyclic_Maxwell_flux_is_its_own_intrinsic_contact_divergence
end
end EMClassification.Tod4
