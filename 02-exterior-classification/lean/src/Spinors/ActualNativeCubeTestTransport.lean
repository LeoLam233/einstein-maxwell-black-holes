import integration_tod3.SpinActualNativeDiracSameCube

/-! Compact smooth physical tests under the exact native-to-product
isomorphism. There is neither a periodic condition nor an enlarged
domain on the native test. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_spin_cube_reference_test_pulls_native
    (Ω : Opens CubePoint) (q : CubePoint→Spin) (hq : ActualSpinChartTest Ω q) (k : Fin 2) :
    let p := fun x=>q (actualSpaceCubeCL x) k
    ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧
      tsupport p⊆actualSpaceCubeCL ⁻¹' (Ω : Set CubePoint) := by
  let p := fun x=>q (actualSpaceCubeCL x) k
  let K := actualSpaceCubeCL.symm '' tsupport (fun y=>q y k)
  have Kc : IsCompact K := (hq k).2.1.image actualSpaceCubeCL.symm.continuous
  have KΩ : K⊆actualSpaceCubeCL ⁻¹' (Ω : Set CubePoint) := by
    rintro _ ⟨y,hy,rfl⟩
    change actualSpaceCubeCL (actualSpaceCubeCL.symm y)∈Ω
    rw [actualSpaceCubeCL.apply_symm_apply]
    exact (hq k).2.2 hy
  have S : tsupport p⊆K := closure_minimal (fun x hx=>by
    change p x≠0 at hx
    by_contra hn
    have e : actualSpaceCubeCL x∉tsupport (fun y=>q y k) := fun hy=>hn
      ⟨actualSpaceCubeCL x,hy,actualSpaceCubeCL.symm_apply_apply x⟩
    exact hx (image_eq_zero_of_notMem_tsupport (f:=fun y=>q y k) (x:=actualSpaceCubeCL x) e))
    Kc.isClosed
  exact ⟨(hq k).1.comp actualSpaceCubeCL.contDiff,Kc.of_isClosed_subset (isClosed_tsupport p) S,
    S.trans KΩ⟩

theorem actual_spin_native_test_writes_cube
    (Ω : Set SpaceModel) (hΩ : IsOpen Ω) (q : SpaceModel→Spin)
    (hq : ∀ k,ContDiff ℝ ∞ (fun x=>q x k) ∧ HasCompactSupport (fun x=>q x k) ∧
      tsupport (fun x=>q x k)⊆Ω) :
    ActualSpinChartTest (⟨actualSpaceCubeCL.symm ⁻¹' Ω,hΩ.preimage actualSpaceCubeCL.symm.continuous⟩ :
      Opens CubePoint) (fun y=>q (actualSpaceCubeCL.symm y)) := by
  intro k
  let p := fun y=>q (actualSpaceCubeCL.symm y) k
  let K := actualSpaceCubeCL '' tsupport (fun x=>q x k)
  have Kc : IsCompact K := (hq k).2.1.image actualSpaceCubeCL.continuous
  have KΩ : K⊆actualSpaceCubeCL.symm ⁻¹' Ω := by
    rintro _ ⟨y,hy,rfl⟩
    change actualSpaceCubeCL.symm (actualSpaceCubeCL y)∈Ω
    rw [actualSpaceCubeCL.symm_apply_apply]
    exact (hq k).2.2 hy
  have S : tsupport p⊆K := closure_minimal (fun y hy=>by
    change p y≠0 at hy
    by_contra hn
    have e : actualSpaceCubeCL.symm y∉tsupport (fun x=>q x k) := fun hx=>hn
      ⟨actualSpaceCubeCL.symm y,hx,actualSpaceCubeCL.apply_symm_apply y⟩
    exact hy (image_eq_zero_of_notMem_tsupport (f:=fun x=>q x k) (x:=actualSpaceCubeCL.symm y) e))
    Kc.isClosed
  exact ⟨(hq k).1.comp actualSpaceCubeCL.symm.contDiff,Kc.of_isClosed_subset (isClosed_tsupport p) S,
    S.trans KΩ⟩

#print axioms actual_spin_cube_reference_test_pulls_native
#print axioms actual_spin_native_test_writes_cube
end
end EMClassification.Tod3.SpinClifford
