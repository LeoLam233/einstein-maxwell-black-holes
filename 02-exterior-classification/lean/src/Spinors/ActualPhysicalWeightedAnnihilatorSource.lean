import integration_tod3.SpinActualAnnihilatorHMinusOneSource
import integration_tod3.SpinActualDiracDensity

/-! The weighted physical chart weak Dirac annihilator directly
feeds the compact H⁻¹ scalar source. The metric volume density
is not a new imposed unknown; its reciprocal only changes the
smooth zeroth-order coefficient of the chart tests. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function MeasureTheory TopologicalSpace SpinWeak SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

theorem densityAdjustedDiracLower_smooth (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat)
    (ρ c : CubePoint→ℝ) (hρ : ContDiff ℝ ∞ ρ) (hc : ContDiff ℝ ∞ c)
    (hA : ∀ i a b,ContDiff ℝ ∞ (fun x=>A i x a b))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun x=>B x a b)) (a b : Fin 2) :
    ContDiff ℝ ∞ (fun x=>densityAdjustedDiracLower A B ρ c x a b) := by
  simp only [densityAdjustedDiracLower,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Complex.real_smul]
  refine (hB a b).add (complex_sum_smooth Finset.univ _ (fun i _=>?_))
  exact (Complex.ofRealCLM.contDiff.comp (hρ.mul (smooth_chartDirectional hc (cubeCoordinate i)))).mul
    (hA i a b)

theorem actual_weighted_Dirac_annihilator_HMinusOne
    (Ω : Opens CubePoint) (u : CubePoint→Spin) (e : Spin)
    (V : Fin 3→CubePoint→Tangent) (B : CubePoint→SpinMat)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun x=>V i x j))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun x=>B x a b))
    (ρ : CubePoint→ℝ) (hρ : ContDiff ℝ ∞ ρ) (pos : ∀ x,0<ρ x)
    (u₂ : writtenSpinLocalL2 Ω u)
    (D : ∀ z,ActualSpinChartTest Ω z→
      ∫ x,ρ x*hRe (u x) (writtenSpinDirac (actualFrameDiracMatrix V) B z x) ∂cubeLebesgue=0)
    (χ : CubePoint→ℝ) (hχ : SmoothLocalTest Ω χ) :
    let z := fun x=>χ x*hRe (u x) e
    ∃ f : CubePoint→ℝ,∃ F : Fin 3→CubePoint→ℝ,
      MemLp z 2 cubeLebesgue ∧ MemLp f 2 cubeLebesgue ∧ (∀ i,MemLp (F i) 2 cubeLebesgue) ∧
        ∀ p : CubePoint→ℝ,ContDiff ℝ ∞ p→
          (∫ x,chartDivergenceScalar (writtenSpinInverseGram V) p x*z x ∂cubeLebesgue)=
            ∫ x,firstOrderTestLoad f F p x ∂cubeLebesgue := by
  let A := actualFrameDiracMatrix V
  let c := fun x=>(ρ x)⁻¹
  let B' := densityAdjustedDiracLower A B ρ c
  have nc (x : CubePoint) := (pos x).ne'
  have hc : ContDiff ℝ ∞ c := hρ.inv nc
  have Q := actual_weighted_dirac_to_plain_chart A B ρ c u hc (fun x (_ : x∈Ω)=>mul_inv_cancel₀ (nc x)) D
  have G := densityAdjustedDiracLower_smooth A B ρ c hρ hc (actualFrameDiracMatrix_smooth V hV) hB
  exact actual_Dirac_annihilator_compact_HMinusOne_source Ω u e V B' hV G u₂ Q χ hχ

#print axioms actual_weighted_Dirac_annihilator_HMinusOne
end
end EMClassification.Tod3.SpinClifford
