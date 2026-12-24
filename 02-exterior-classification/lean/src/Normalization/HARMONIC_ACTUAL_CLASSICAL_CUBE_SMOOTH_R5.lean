import TOD2_NORM_HARMONIC_ACTUAL_CLASSICAL_TO_WEAK_TEST_R4
import integration_tod3.SpinActualLocalSmoothVariationalScalar
import integration_tod3.SpinActualSpaceCubeVolume

/-! Bootstrap the original C² coordinate correction by the known
local variational elliptic theorem. The weak representative agrees
everywhere on the original open chart by continuity and Haar support. -/
namespace EMClassification
open Set Filter MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinCompactness
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1000000 in
theorem norm_actual_harmonic_C2_classical_cube_solution_is_same_smooth
    (Ω:Opens CubePoint) (x:CubePoint) (hx:x∈Ω)
    (A:Ix3→Ix3→CubePoint→ℝ) (a:∀i j,ContDiffOn ℝ ∞ (A i j) Ω)
    (sym:∀ y∈Ω,∀i j,A i j y=A j i y)
    (κ:ℝ) (κ0:0<κ)
    (ell:∀y∈Ω,∀v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v)
    (u f:CubePoint→ℝ) (U:ContDiffOn ℝ 2 u Ω) (S:ContDiffOn ℝ ∞ f Ω)
    (L2:MemLp u 2 (cubeLebesgue.restrict Ω))
    (P:∀y∈Ω,
      (∑ j:Ix3,chartDirectional (cubeCoordinate j)
        (fun w=>∑ i:Ix3,A j i w*chartDirectional (cubeCoordinate i) u w) y)=f y) :
    ContDiffAt ℝ ∞ u x := by
  let G:=fun i y=>chartDirectional (cubeCoordinate i) u y
  let V:=fun j y=>∑ i:Ix3,A j i y*G i y
  let b:=fun j y=>chartDirectional (cubeCoordinate j) (V j) y
  have G1 (i:Ix3) : ContDiffOn ℝ 1 (G i) Ω :=
    (U.fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply contDiffOn_const
  have V1 (j:Ix3) : ContDiffOn ℝ 1 (V j) Ω := ContDiffOn.sum (fun i _=>
    ((a j i).of_le (by simp)).mul (G1 i))
  have b0 (j:Ix3) : ContDiffOn ℝ 0 (b j) Ω :=
    ((V1 j).fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply contDiffOn_const
  have uI := U.continuousOn.locallyIntegrableOn (μ:=cubeLebesgue) Ω.isOpen.measurableSet
  have gI (i:Ix3) := (G1 i).continuousOn.locallyIntegrableOn (μ:=cubeLebesgue) Ω.isOpen.measurableSet
  have vI (i:Ix3) := (V1 i).continuousOn.locallyIntegrableOn (μ:=cubeLebesgue) Ω.isOpen.measurableSet
  have bI (i:Ix3) := (b0 i).continuousOn.locallyIntegrableOn (μ:=cubeLebesgue) Ω.isOpen.measurableSet
  have WG (i:Ix3) : TestedWeakDerivative cubeLebesgue Ω (cubeCoordinate i) u (G i) :=
    norm_actual_classical_chart_derivative_is_same_weak cubeLebesgue Ω u (G i) (cubeCoordinate i)
      (fun y hy=>((U y hy).contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt (by norm_num))
      uI (gI i) (fun _ _=>rfl)
  have WV (j:Ix3) : TestedWeakDerivative cubeLebesgue Ω (cubeCoordinate j) (V j) (b j) :=
    norm_actual_classical_chart_derivative_is_same_weak cubeLebesgue Ω (V j) (b j) (cubeCoordinate j)
      (fun y hy=>(((V1 j) y hy).contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt (by norm_num))
      (vI j) (bI j) (fun _ _=>rfl)
  have W (p:CubePoint→ℝ) (hp:SmoothLocalTest Ω p) :
      (∫ y,actualCubeDivergenceVariationalDensity A G p y ∂cubeLebesgue)=
        -(∫ y,p y*f y ∂cubeLebesgue) := by
    have H := norm_actual_classical_divergence_is_same_variational cubeLebesgue Ω cubeCoordinate
      V b f WV vI bI P p hp
    have J : (fun y=>∑j:Ix3,chartDirectional (cubeCoordinate j) p y*V j y)=
        actualCubeDivergenceVariationalDensity A G p := by
      funext y
      unfold V actualCubeDivergenceVariationalDensity
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hy:y∈Ω
      · rw [sym y hy j i]
        ring
      · have E : chartDirectional (cubeCoordinate j) p y=0 := by
          let S:=tsupport p
          have M : y∈Sᶜ := fun h=>hy (hp.2.2 h)
          have K : p=ᶠ[𝓝 y] (fun _ :CubePoint=>0) :=
            (show ∀ᶠ z in 𝓝 y,z∈Sᶜ from (isClosed_tsupport (f:=p)).isOpen_compl.mem_nhds M).mono
              (fun z hz=>image_eq_zero_of_notMem_tsupport hz)
          unfold chartDirectional
          rw [K.fderiv_eq]
          simp
        simp only [E,zero_mul,mul_zero]
    rwa [J] at H
  obtain ⟨D,dx,DO,q,qS,qE⟩ :=
    actual_smooth_forced_scalar_on_chart_same_variational_solution Ω x hx A a sym κ κ0 ell
      u f G L2 S uI gI WG W
  have E : EqOn q u D := MeasureTheory.Measure.eqOn_of_ae_eq qE qS.continuousOn
    (U.continuousOn.mono DO) (by rw [D.isOpen.interior_eq];exact subset_closure)
  exact ((qS x dx).contDiffAt (D.isOpen.mem_nhds dx)).congr_of_eventuallyEq
    ((show ∀ᶠ y in 𝓝 x,y∈D from D.isOpen.mem_nhds dx).mono (fun _ h=>(E h).symm))

theorem norm_actual_cube_spatial_direction_reads_original_axis (i:Ix3) :
    actualSpaceCubeCL.symm (cubeCoordinate i)=endUnitAxis i := by
  apply actualSpaceCubeCL.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change cubeCoordinate i=((endUnitAxis i 0,endUnitAxis i 1),endUnitAxis i 2)
  fin_cases i <;> rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_C2_classical_cube_solution_is_same_smooth
#print axioms EMClassification.norm_actual_cube_spatial_direction_reads_original_axis
