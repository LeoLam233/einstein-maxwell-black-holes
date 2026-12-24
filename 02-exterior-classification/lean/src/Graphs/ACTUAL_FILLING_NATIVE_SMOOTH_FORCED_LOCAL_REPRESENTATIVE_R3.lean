import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CUBE_WEAK_R4
import integration_tod3.SpinActualLocalSmoothVariationalScalar

/-! The ordinary Euclidean actual graph height is sent to the
fixed product chart only through the original volume-preserving
linear coordinate map. Its local regular representative is
then returned to the same height, on the same original chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinCompactness EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 1900000 in
theorem actualFilling_native_smooth_forced_local_representative
    (O : Opens SpaceModel) (z : SpaceModel) (zO : z∈O)
    (finite : IsFiniteMeasure ((volume : Measure SpaceModel).restrict O))
    (a : Ix3→Ix3→SpaceModel→ℝ) (aC : ∀ i j,ContDiffOn ℝ ∞ (a i j) O)
    (sym : ∀ x∈O,∀ i j,a i j x=a j i x)
    (κ : ℝ) (κ₀ : 0<κ)
    (ell : ∀ x∈O,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>a i j x) v)
    (u f : SpaceModel→ℝ) (G : Ix3→SpaceModel→ℝ)
    (u2 : MemLp u 2 ((volume : Measure SpaceModel).restrict O))
    (G2 : ∀ j,MemLp (G j) 2 ((volume : Measure SpaceModel).restrict O))
    (fC : ContDiffOn ℝ ∞ f O)
    (D : ∀ i,TestedWeakDerivative (volume : Measure SpaceModel) O (endUnitAxis i) u (G i))
    (weak : ∀ φ,SmoothLocalTest O φ→
      (∫ y,∑ j : Ix3,∑ i : Ix3,(a i j y*chartDirectional (endUnitAxis i) φ y)*G j y)=
        -(∫ y,φ y*f y)) :
    ∃ V : Opens SpaceModel,z∈V ∧ (V:Set SpaceModel)⊆O ∧
      ∃ q : SpaceModel→ℝ,ContDiffOn ℝ ∞ q V ∧ q=ᵐ[(volume : Measure SpaceModel).restrict V] u := by
  classical
  let L : SpaceModel ≃L[ℝ] CubePoint := actualSpaceCubeCL
  let Q := actualCubeImageOpen O O.isOpen
  let a' := fun j i=>a i j ∘ L.symm
  let u' := u ∘ L.symm
  let f' := f ∘ L.symm
  let G' := fun j=>G j ∘ L.symm
  have Qt : MapsTo L.symm Q O := fun _ h=>h
  have Qz : L z∈Q := by
    change L.symm (L z)∈O
    rwa [L.symm_apply_apply]
  have aC' (j i : Ix3) : ContDiffOn ℝ ∞ (a' j i) Q :=
    (aC i j).comp L.symm.contDiff.contDiffOn Qt
  have fC' : ContDiffOn ℝ ∞ f' Q :=
    fC.comp L.symm.contDiff.contDiffOn Qt
  have u2' := actualFilling_native_cube_same_scalar_memLp O u u2
  have G2' (j : Ix3) := actualFilling_native_cube_same_scalar_memLp O (G j) (G2 j)
  have finiteQ : IsFiniteMeasure (cubeLebesgue.restrict Q) := by
    have H : actualSpaceCubeEquiv ⁻¹' (Q:Set CubePoint)=(O:Set SpaceModel) := by
      ext x
      change L.symm (actualSpaceCubeEquiv x)∈O↔x∈O
      rw [actual_spaceCubeEquiv_sameCL,L.symm_apply_apply]
    have P := actual_spaceCubeEquiv_preserves_cube_restrict Q Q.isOpen.measurableSet
    rw [H] at P
    exact ⟨by rw [←P.map_eq,Measure.map_apply P.measurable MeasurableSet.univ,
      Set.preimage_univ]; exact @measure_lt_top _ _ _ finite _⟩
  let _ : IsFiniteMeasure (cubeLebesgue.restrict Q) := finiteQ
  have uI : IntegrableOn u' Q cubeLebesgue := u2'.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have u1 : LocallyIntegrableOn u' Q cubeLebesgue := uI.locallyIntegrableOn
  have g1 (j : Ix3) : LocallyIntegrableOn (G' j) Q cubeLebesgue := by
    have gI : IntegrableOn (G' j) Q cubeLebesgue := (G2' j).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
    exact gI.locallyIntegrableOn
  have variational (φ : CubePoint→ℝ) (φT : SmoothLocalTest Q φ) :
      (∫ y,actualCubeDivergenceVariationalDensity a' G' φ y ∂cubeLebesgue)=
        -(∫ y,φ y*f' y ∂cubeLebesgue) := by
    let ψ := φ ∘ L
    have ψT := actualFilling_native_cube_same_scalar_test O φ φT
    have strong (x : SpaceModel) (i : Ix3) :
        chartDirectional (endUnitAxis i) ψ x=chartDirectional (cubeCoordinate i) φ (L x) := by
      have E := ((φT.1.differentiable (by simp) (L x)).hasFDerivAt).comp x L.hasFDerivAt
      change (fderiv ℝ ψ x) (endUnitAxis i)=(fderiv ℝ φ (L x)) (cubeCoordinate i)
      rw [E.fderiv,ContinuousLinearMap.comp_apply]
      exact congrArg (fun a=>fderiv ℝ φ (L x) a) (actual_native_axis_maps_to_spin_axis i)
    rw [←actual_spaceCubeEquiv_preserves_volume.integral_comp',
      ←actual_spaceCubeEquiv_preserves_volume.integral_comp']
    have E : (actualSpaceCubeEquiv : SpaceModel→CubePoint)=L := funext actual_spaceCubeEquiv_sameCL
    rw [E]
    have H (x : SpaceModel) :
        actualCubeDivergenceVariationalDensity a' G' φ (L x)=
          ∑ j : Ix3,∑ i : Ix3,(a i j x*chartDirectional (endUnitAxis i) ψ x)*G j x := by
      simp only [actualCubeDivergenceVariationalDensity,a',G',Function.comp_apply,
        L.symm_apply_apply,strong]
    have I (x : SpaceModel) : φ (L x)*f' (L x)=ψ x*f x := by
      change φ (L x)*f (L.symm (L x))=_
      rw [L.symm_apply_apply]
      rfl
    simpa only [Function.comp_def,H,I] using weak ψ ψT
  obtain ⟨W,zW,WO,q,qC,qEq⟩ := actual_smooth_forced_scalar_on_chart_same_variational_solution
    Q (L z) Qz a' aC'
    (fun y hy i j=>sym (L.symm y) (Qt hy) j i) κ κ₀
    (fun y hy v=>by
      have H : (fun i j=>a' i j y)=(fun i j=>a i j (L.symm y)) := by
        funext i j
        exact sym (L.symm y) (Qt hy) j i
      rw [H]; exact ell (L.symm y) (Qt hy) v)
    u' f' G' u2' fC' u1 g1 (fun j=>actualFilling_native_cube_same_weak_derivative O u (G j) j (D j))
    variational
  let V : Opens SpaceModel := ⟨L ⁻¹' (W:Set CubePoint),W.isOpen.preimage L.continuous⟩
  have VO : (V:Set SpaceModel)⊆O := fun y hy=>by
    have h := Qt (WO hy)
    rwa [L.symm_apply_apply] at h
  have M := actual_spaceCubeEquiv_preserves_cube_restrict W W.isOpen.measurableSet
  have R := M.quasiMeasurePreserving.ae_eq_comp qEq
  have E : (actualSpaceCubeEquiv : SpaceModel→CubePoint)=L := funext actual_spaceCubeEquiv_sameCL
  rw [E] at R
  have R' : (q ∘ L) =ᵐ[(volume : Measure SpaceModel).restrict V] u := by
    change (q ∘ L)=ᵐ[(volume : Measure SpaceModel).restrict (L ⁻¹' (W:Set CubePoint))] u
    simpa only [u',Function.comp_def,L.symm_apply_apply] using R
  exact ⟨V,zW,VO,q ∘ L,qC.comp L.contDiff.contDiffOn (fun _ h=>h),R'⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_smooth_forced_local_representative