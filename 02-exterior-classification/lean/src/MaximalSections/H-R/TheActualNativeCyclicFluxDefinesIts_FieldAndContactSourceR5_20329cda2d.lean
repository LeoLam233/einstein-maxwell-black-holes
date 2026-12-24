
import C30RTod5TheActualSignedMaxwellCyclicFluxGivesTheIntrinsicDivergenceInTheSamePhysicalFrameR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Tod3.PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

def c30rTod5ActualCyclicFluxField (ρ : SpaceModel→ℝ) (σ : ℝ)
    (U : SpaceModel→Ix3→ℝ) : SpaceModel→Ix3→ℝ :=
  fun y i=>σ*U y i/ρ y

/-- Use the actual differentiated cyclic component on the actual
graph to define the coordinate field. This avoids any need to
differentiate the choice of an oriented orthonormal frame. That
frame is used only to identify the field and its scalar source at
the same point. -/
theorem c30rTod5_the_actual_Maxwell_cyclic_flux_pays_its_own_physical_field_differential_and_divergence
    (h : SpaceModel→Matrix Ix3 Ix3 ℝ) (U : SpaceModel→Ix3→ℝ) (x : SpaceModel)
    (ε σ : ℝ) (eps : ε=1 ∨ ε= -1) (ss : σ=1 ∨ σ= -1)
    (J : Matrix Ix3 Ix3 ℝ) (u c V : V3) (Ω : Matrix Ix3 Ix3 ℝ) (hJ : IsUnit J.det)
    (signed : J.det=ε*actualHorizontalChartDensity h x)
    (pos : 0<(h x).det)
    (hd : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x)
    (hs : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (du : ∀ i,DifferentiableAt ℝ (fun y=>U y i) x)
    (curv : Ω=J.transpose*horizontalVolumeMatrix c*J)
    (source : (∑ i : Ix3,fderiv ℝ (fun y=>U y i) x (horizontalSpatialAxis i))
       = ∑ i : Ix3,Ω (horizontalCyclicFirst i) (horizontalCyclicSecond i)*u i)
    (spatial : ∀ i,U x i=σ*(J.det*((J⁻¹ *ᵥ V) i))) :
    let ρs := fun y=>ε*actualHorizontalChartDensity h y
    let Z := c30rTod5ActualCyclicFluxField ρs σ U
    (∀ i,DifferentiableAt ℝ (fun y=>Z y i) x) ∧
    Z x=J⁻¹ *ᵥ V ∧ actualHorizontalIntrinsicDivergence h Z x=σ*dot3 c (J⁻¹.transpose *ᵥ u) := by
  intro ρs Z
  have rs : ρs x=J.det := signed.symm
  have nz : ρs x≠0 := by rw [rs]; exact isUnit_iff_ne_zero.mp hJ
  have en : ε≠0 := by rcases eps with h|h <;> rw [h] <;> norm_num
  have sig : σ*σ=1 := by rcases ss with h|h <;> rw [h] <;> norm_num
  have dρ : DifferentiableAt ℝ ρs x :=
    (actualHorizontal_density_chart_partial h x 0 pos hd).1.const_mul ε
  have dZ (i : Ix3) : DifferentiableAt ℝ (fun y : SpaceModel=>Z y i) x := by
    have dU : DifferentiableAt ℝ (fun y : SpaceModel=>σ*U y i) x := (du i).const_mul σ
    have e : (fun y : SpaceModel=>Z y i)=((fun y : SpaceModel=>σ*U y i)*ρs⁻¹) := by
      funext y
      change σ*U y i/ρs y=σ*U y i*(ρs y)⁻¹
      exact div_eq_mul_inv _ _
    rw [e]
    exact dU.mul (dρ.inv nz)
  have reading : Z x=J⁻¹ *ᵥ V := by
    funext i
    change σ*U x i/ρs x=(J⁻¹ *ᵥ V) i
    rw [spatial i,rs]
    apply (div_eq_iff (isUnit_iff_ne_zero.mp hJ)).2
    calc
      _ = (σ*σ)*(J.det*((J⁻¹ *ᵥ V) i)) := by ring
      _ = _ := by rw [sig,one_mul,mul_comm]
  have flux (i : Ix3) :
      (fun y=>U y i)=ᶠ[𝓝 x] fun y=>σ*(ρs y*Z y i) :=
    (dρ.continuousAt.eventually_ne nz).mono (fun y hy=>by
      change U y i=σ*(ρs y*(σ*U y i/ρs y))
      have rr : ρs y*(σ*U y i/ρs y)=σ*U y i := by
        field_simp [hy] <;> ring
      rw [rr,←mul_assoc,sig,one_mul])
  exact ⟨dZ,reading,c30rTod5_the_actual_signed_cyclic_Maxwell_flux_is_its_own_intrinsic_contact_divergence
    h Z U x ρs ε σ en ss J u c Ω hJ rs pos hd hs dZ (EventuallyEq.rfl) flux curv source⟩

#print axioms c30rTod5_the_actual_Maxwell_cyclic_flux_pays_its_own_physical_field_differential_and_divergence
end
end EMClassification.Tod4
