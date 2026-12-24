import integration_tod3.SpinActualPhysicalWeightedAnnihilatorSource
import integration_tod3.SpinActualPeriodicHMinusOneRead

/-! Strengthen the physical weighted annihilator H⁻¹ receipt by
retaining the support of both actual source slots. A second, larger
cutoff may then replace the principal coefficient only beyond this
common support and periodize it without modifying the equation. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function MeasureTheory TopologicalSpace SpinWeak SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

set_option maxHeartbeats 1900000 in
theorem actual_weighted_Dirac_supported_HMinusOne
    (Ω W : Opens CubePoint) (u : CubePoint→Spin) (e : Spin)
    (V : Fin 3→CubePoint→Tangent) (B : CubePoint→SpinMat)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun x=>V i x j))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun x=>B x a b))
    (ρ : CubePoint→ℝ) (hρ : ContDiff ℝ ∞ ρ) (pos : ∀ x,0<ρ x)
    (u₂ : writtenSpinLocalL2 Ω u)
    (D : ∀ z,ActualSpinChartTest Ω z→
      ∫ x,ρ x*hRe (u x) (writtenSpinDirac (actualFrameDiracMatrix V) B z x) ∂cubeLebesgue=0)
    (χ : CubePoint→ℝ) (hχ : SmoothLocalTest Ω χ) (hχW : tsupport χ⊆W) :
    let z := fun x=>χ x*hRe (u x) e
    ∃ f : CubePoint→ℝ,∃ F : Fin 3→CubePoint→ℝ,
      MemLp z 2 cubeLebesgue ∧ MemLp f 2 cubeLebesgue ∧ (∀ i,MemLp (F i) 2 cubeLebesgue) ∧
      support z⊆W ∧ support f⊆W ∧ (∀ i,support (F i)⊆W) ∧
      ∀ p : CubePoint→ℝ,ContDiff ℝ ∞ p→
        (∫ x,chartDivergenceScalar (writtenSpinInverseGram V) p x*z x ∂cubeLebesgue)=
          ∫ x,firstOrderTestLoad f F p x ∂cubeLebesgue := by
  let A := actualFrameDiracMatrix V
  let c := fun x=>(ρ x)⁻¹
  let B' := densityAdjustedDiracLower A B ρ c
  let M := writtenSpinInverseGram V
  let w := fun x=>hRe (u x) e
  let f := fun x=>hRe (u x) (writtenSpinLowerZero A B' x e)
  let F := fun i x=>hRe (u x) (writtenSpinLowerOne V A B' i x e)
  have hA := actualFrameDiracMatrix_smooth V hV
  have hM := writtenSpinInverseGram_smooth V hV
  have nc (x : CubePoint) := (pos x).ne'
  have hc : ContDiff ℝ ∞ c := hρ.inv nc
  have Q := actual_weighted_dirac_to_plain_chart A B ρ c u hc (fun x (_ : x∈Ω)=>mul_inv_cancel₀ (nc x)) D
  have G := densityAdjustedDiracLower_smooth A B ρ c hρ hc hA hB
  have O (a : Fin 2) := writtenSpinLowerZero_smooth_fixed A B' e hA G a
  have I (i : Fin 3) (a : Fin 2) := writtenSpinLowerOne_smooth_fixed V A B' e hV hA G i a
  have P := actual_weak_Dirac_component_divergence_source V B' u e hV G
    (writtenSpinLocalL2_locallyIntegrable u₂) Q
  let g := localizedScalarLoad M w f χ F
  let gF := localizedDivergenceLoad M w χ F
  have m0 : MemLp (fun x=>χ x*w x) 2 cubeLebesgue :=
    actual_fixed_test_read_L2 u₂ (W:=fun _=>e) (fun _=>contDiff_const) hχ
  have m1 : MemLp (fun x=>χ x*f x) 2 cubeLebesgue := actual_fixed_test_read_L2 u₂ O hχ
  have m2 := true_L2_finset_sum Finset.univ (fun i x=>chartDirectional (cubeCoordinate i) χ x*F i x)
    (fun i _=>actual_fixed_test_read_L2 u₂ (I i) (hχ.directional (cubeCoordinate i)))
  have m3 : MemLp (fun x=>chartDivergenceScalar M χ x*w x) 2 cubeLebesgue :=
    actual_fixed_test_read_L2 u₂ (W:=fun _=>e) (fun _=>contDiff_const) (chart_divergence_test M hM hχ)
  have S := actual_localized_divergence_support M hM w f χ F
    (show SmoothLocalTest W χ from ⟨hχ.1,hχ.2.1,hχW⟩)
  refine ⟨g,gF,m0,(m1.add m2).sub m3,fun i=>?_ ,S.1,S.2.1,S.2.2,fun p hp=>?_⟩
  · exact (actual_fixed_test_read_L2 u₂ (I i) hχ).sub
      (actual_fixed_test_read_L2 u₂ (W:=fun _=>e) (fun _=>contDiff_const)
        (chart_cutoffFluxWeight_test M hM hχ i))
  · exact actual_weak_chart_divergence_localization M hM w f χ F
      P.1 P.2.1 P.2.2.1 hχ P.2.2.2 p hp

#print axioms actual_weighted_Dirac_supported_HMinusOne
end
end EMClassification.Tod3.SpinClifford
