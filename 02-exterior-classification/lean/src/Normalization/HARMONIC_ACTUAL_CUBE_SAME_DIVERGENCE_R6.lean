import TOD2_NORM_HARMONIC_ACTUAL_CLASSICAL_CUBE_SMOOTH_R5
import TOD2_NORM_HARMONIC_ORIGINAL_GAMMA_NATIVE_OPERATOR_R3

/-! No change of the physical source or local weak formulation is
needed to use the cube regularity result: the true linear axis
equivalence carries each original divergence slot exactly. -/
namespace EMClassification
open Set Filter MeasureTheory Metric TopologicalSpace Tod4
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinCompactness
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_true_cube_pull_reads_same_axis
    (u:SpaceModel→ℝ) (z:CubePoint)
    (D:DifferentiableAt ℝ u (actualSpaceCubeCL.symm z)) (i:Ix3) :
    chartDirectional (cubeCoordinate i) (u ∘ actualSpaceCubeCL.symm) z=
      graphDir (endUnitAxis i) u (actualSpaceCubeCL.symm z) := by
  have H := D.hasFDerivAt.comp z actualSpaceCubeCL.symm.hasFDerivAt
  unfold chartDirectional graphDir
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  change (fderiv ℝ u (actualSpaceCubeCL.symm z)) (actualSpaceCubeCL.symm (cubeCoordinate i))=_
  rw [norm_actual_cube_spatial_direction_reads_original_axis]

theorem norm_actual_harmonic_true_cube_divergence_reads_same_original
    (A:Ix3→Ix3→SpaceModel→ℝ) (u:SpaceModel→ℝ) (z:CubePoint)
    (O:Opens SpaceModel) (Z:actualSpaceCubeCL.symm z∈O)
    (a:∀i j,ContDiffOn ℝ ∞ (A i j) O) (U:ContDiffOn ℝ 2 u O) :
    (∑j:Ix3,chartDirectional (cubeCoordinate j)
      (fun w=>∑i:Ix3,A j i (actualSpaceCubeCL.symm w)*
        chartDirectional (cubeCoordinate i) (u ∘ actualSpaceCubeCL.symm) w) z)=
    ∑j:Ix3,graphDir (endUnitAxis j)
      (fun y=>∑i:Ix3,A j i y*graphDir (endUnitAxis i) u y) (actualSpaceCubeCL.symm z) := by
  let L:=actualSpaceCubeCL.symm
  have G (i:Ix3) : ContDiffOn ℝ 1 (graphDir (endUnitAxis i) u) O :=
    (U.fderiv_of_isOpen O.isOpen (by norm_num)).clm_apply contDiffOn_const
  have Ω : IsOpen (L ⁻¹' (O:Set SpaceModel)) := O.isOpen.preimage L.continuous
  have T : ∀ᶠ w in 𝓝 z,L w∈O := Ω.mem_nhds Z
  apply Finset.sum_congr rfl
  intro j _
  let F := fun y=>∑i:Ix3,A j i y*graphDir (endUnitAxis i) u y
  have J : (fun w=>∑i:Ix3,A j i (L w)*
        chartDirectional (cubeCoordinate i) (u ∘ L) w)=ᶠ[𝓝 z] (F ∘ L) :=
    T.mono (fun w W=>by
      change (∑i:Ix3,A j i (L w)*chartDirectional (cubeCoordinate i) (u ∘ L) w)=F (L w)
      unfold F
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_actual_harmonic_true_cube_pull_reads_same_axis u w
        (((U _ W).contDiffAt (O.isOpen.mem_nhds W)).differentiableAt (by norm_num)) i])
  have D : ContDiffOn ℝ 1 F O :=
    ContDiffOn.sum (fun i _=>((a j i).of_le (by simp)).mul (G i))
  have DD : DifferentiableAt ℝ F (L z) :=
    ((D _ Z).contDiffAt (O.isOpen.mem_nhds Z)).differentiableAt (by norm_num)
  have T := congrArg (fun D:CubePoint→L[ℝ]ℝ=>D (cubeCoordinate j)) J.fderiv_eq
  exact T.trans (norm_actual_harmonic_true_cube_pull_reads_same_axis F z DD j)

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_true_cube_pull_reads_same_axis
#print axioms EMClassification.norm_actual_harmonic_true_cube_divergence_reads_same_original
