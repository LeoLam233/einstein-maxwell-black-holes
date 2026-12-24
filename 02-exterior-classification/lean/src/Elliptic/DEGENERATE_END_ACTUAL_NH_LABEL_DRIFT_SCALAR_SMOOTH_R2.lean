import integration_tod3.SpinActualScalarSystemTranslatedSmooth

/-! The genuine drift stays in divergence form. This is one species
of the existing native elliptic regularity theorem, not an
additional unknown or a presupposed smooth first derivative. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open Tod3.SpinWeak Tod3.SpinCompactness
open scoped Topology ContDiff ENNReal BigOperators
noncomputable section

theorem actualNHLabel_native_drift_stationary_scalar_same_L2_smooth
    (Ω : Opens CubePoint) (x : CubePoint) (X : x∈Ω)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (C : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sym : ∀ y∈Ω,∀ i j,A i j y=A j i y)
    (c : ℝ) (c₀ : 0<c)
    (ell : ∀ y∈Ω,∀ v,c*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v)
    (u : CubePoint→ℝ) (b : Fin 3→CubePoint→ℝ) (B : ∀ i,ContDiff ℝ ∞ (b i))
    (u2 : MemLp u 2 (cubeLebesgue.restrict Ω))
    (weak : weakChartDivergenceEquation cubeLebesgue Ω A u 0 (fun i y=>b i y*u y)) :
    ∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆Ω ∧
      ∃ q : CubePoint→ℝ,ContDiffOn ℝ ∞ q W ∧ q=ᵐ[cubeLebesgue.restrict W] u := by
  let U : Fin 1→CubePoint→ℝ := fun _=>u
  let Z : Fin 1→Fin 1→CubePoint→ℝ := fun _ _=>0
  let F : Fin 3→Fin 1→Fin 1→CubePoint→ℝ := fun k _ _=>b k
  have z (i : Fin 1) : actualScalarRow (Z i) U=0 := by
    funext y
    simp [Z,U,actualScalarRow]
  have t (i : Fin 1) : (fun k=>actualScalarRow (F k i) U)=(fun k y=>b k y*u y) := by
    funext k y
    simp [F,U,actualScalarRow]
  let S : ActualScalarDivergenceSystem (Fin 1) Ω A :=
    {u:=U,Z:=Z,F:=F,mu:=fun _=>u2,zSmooth:=fun _ _=>contDiff_const,
     fSmooth:=fun k _ _=>B k,equation:=by
       intro i
       rw [z i,t i]
       exact weak}
  exact actual_scalar_system_smooth_any_chart_point Ω x X A C sym c c₀ ell S 0

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNHLabel_native_drift_stationary_scalar_same_L2_smooth
