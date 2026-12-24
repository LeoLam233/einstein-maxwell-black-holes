import C30RSeatSpin.OriginalPhysicalTheSameOddFiniteSeamReadsItsTrueAngularTangentAndAllFourOriginalMixedZeroRows
import C30RSeatSpin.OriginalPhysicalTheSameFiniteRegularCutoffHasItsExactTrueReflectionAndMeasuredSeamWithoutChoosingAnotherRadius

/-! The physical normal covector used by the compact weak flux is not
independent of the regular chart and its true angular screen. The
original smooth global cutoff is exactly the original scaled first
coordinate at the seam, and the odd graph sends its kernel to the
actual two null-normal angular block. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford ChartCovariance EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {X I : Type*} [TopologicalSpace X] [ChartedSpace SpaceModel X] {U : Set X}

theorem the_same_original_finite_cutoff_differential_is_exactly_its_actual_scaled_native_radial_covector
    (D : ActualPhysicalSphericalSeamNormalCover X I U) (i : I)
    (k : OpenPartialHomeomorph X SpaceModel) (z : SpaceModel) (zero : z 0=0)
    (c : ℝ) (cp : 0<c)
    (W : Set SpaceModel) (wo : IsOpen W) (wz : z∈W)
    (written : ∀y∈W,k.symm y∈D.O i ∧ D.t i (k.symm y)=c*y 0) :
    let ℓ := fderiv ℝ (D.signed ∘ k.symm) z
    (∀v,ℓ v=c*v 0) ∧ (∀v,ℓ v=0↔v 0=0) := by
  intro ℓ
  let p : SpaceModel→L[ℝ] ℝ := c • (PiLp.proj 2 (fun _ : Ix3=>ℝ) 0)
  have pRead (v : SpaceModel) : p v=c*v 0 := rfl
  have small : |p z|<2 := by rw [pRead,zero,mul_zero,abs_zero]; norm_num
  have ck : ∀ᶠ y in 𝓝 z,|p y|<2 :=
    p.continuous.continuousAt.abs.eventually_lt continuousAt_const small
  have comp : (D.signed ∘ k.symm)=ᶠ[𝓝 z] (p : SpaceModel→ℝ) := by
    filter_upwards [wo.mem_nhds wz,ck] with y hy hs
    obtain ⟨atRoom,linear⟩ := written y hy
    rw [Function.comp_apply,D.read i _ atRoom,linear,←pRead]
    exact actual_spin_signed_profile_is_smooth_equal_to_the_original_normal_and_strictly_has_its_true_sign.2.1 _ hs.le
  have eq : ℓ=p := comp.fderiv_eq.trans p.hasFDerivAt.fderiv
  refine ⟨fun v=>?_,fun v=>?_⟩
  · rw [eq,pRead]
  · rw [eq,pRead,mul_eq_zero]
    simp [cp.ne']

theorem the_cutoff_of_the_very_same_actual_odd_finite_graph_produces_its_own_angular_screen_and_every_original_mixed_zero_row
    (D : ActualPhysicalSphericalSeamNormalCover X I U) (i : I)
    (k : OpenPartialHomeomorph X SpaceModel) (z : SpaceModel) (zero : z 0=0)
    (c : ℝ) (cp : 0<c)
    (W : Set SpaceModel) (wo : IsOpen W) (wz : z∈W)
    (written : ∀y∈W,k.symm y∈D.O i ∧ D.t i (k.symm y)=c*y 0)
    (w : SpaceModel→ℝ) (odd : ∀x,w (actualGraphFaceReflect x)= -w x)
    (diff : DifferentiableAt ℝ w z)
    (Q : SpaceTimeModel≃L[ℝ] SpaceTimeModel)
    (axes : ∀v : SpaceTimeModel,(Q v 0=0 ∧ Q v 1=0)↔v 0=0 ∧ v 1=0)
    (g F K : Cov2) (x : SpaceTimeModel) (phase : ℝ) (hand : phase=1 ∨ phase= -1)
    (split : c30rTod6ActualTensorIsSplit (g x))
    (positive : ∀a : SpaceTimeModel,a 0=0 → a 1=0 → a≠0 → 0<chartB g x a a)
    (four : c30rTod6PhysicalEndMixedRows g F K x) :
    let ℓ := fderiv ℝ (D.signed ∘ k.symm) z
    let J := Q.toContinuousLinearMap.comp (fderiv ℝ (actualStationaryGraphWrittenInclusion w) z)
    let S := ℓ.ker.map J.toLinearMap
    (∀v,ℓ v=c*v 0) ∧
    (∀v : SpaceTimeModel,v∈S ↔ v 0=0 ∧ v 1=0) ∧
    ∀n v : SpaceTimeModel,(∀a∈S,chartB g x n a=0) → v∈S →
      chartB F x n v=0 ∧ chartB (writtenFixedHodge g F phase) x n v=0 ∧
      chartB K x n v=0 ∧ chartB (writtenFixedHodge g K phase) x n v=0 := by
  intro ℓ J S
  obtain ⟨rad,kernel⟩ := the_same_original_finite_cutoff_differential_is_exactly_its_actual_scaled_native_radial_covector
    D i k z zero c cp W wo wz written
  have screen : ∀v : SpaceTimeModel,v∈S ↔ v 0=0 ∧ v 1=0 :=
    the_same_odd_finite_graph_in_its_true_regular_to_null_axes_gives_the_exact_angular_screen_as_the_image_of_its_own_radial_kernel
      w z zero odd diff Q axes ℓ kernel
  exact ⟨rad,screen,the_original_four_zero_rows_apply_to_the_full_physical_orthogonal_complement_of_that_exact_angular_tangent_plane
    g F K x phase hand split positive four S screen⟩

#print axioms the_same_original_finite_cutoff_differential_is_exactly_its_actual_scaled_native_radial_covector
#print axioms the_cutoff_of_the_very_same_actual_odd_finite_graph_produces_its_own_angular_screen_and_every_original_mixed_zero_row
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
