import integration_tod3.SpinActualDiracWeakScalarSource
import integration_tod3.SpinActualLocalizedSourceL2

/-! Collect the actual L² annihilator, exact chart Dirac equation,
and true compact localization into the scalar H⁻¹ source used for
the original weak elliptic inversion. Input is only local L² of
the four real spinor components, not H¹ or H² of the annihilator. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function MeasureTheory TopologicalSpace SpinWeak SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

def writtenSpinLocalL2 (Ω : Opens CubePoint) (u : CubePoint→Spin) : Prop :=
  ∀ j,MemLp (fun x=>(u x j).re) 2 (cubeLebesgue.restrict Ω) ∧
    MemLp (fun x=>(u x j).im) 2 (cubeLebesgue.restrict Ω)

theorem writtenSpinLocalL2_locallyIntegrable {Ω : Opens CubePoint} {u : CubePoint→Spin}
    (h : writtenSpinLocalL2 Ω u) :
    writtenSpinLocallyIntegrable cubeLebesgue Ω u :=
  fun i=>⟨locallyIntegrableOn_of_locallyIntegrable_restrict ((h i).1.locallyIntegrable (by norm_num)),
    locallyIntegrableOn_of_locallyIntegrable_restrict ((h i).2.locallyIntegrable (by norm_num))⟩

theorem actual_fixed_test_read_L2 {Ω : Opens CubePoint} {u W : CubePoint→Spin}
    {p : CubePoint→ℝ} (h : writtenSpinLocalL2 Ω u)
    (hW : ∀ j,ContDiff ℝ ∞ (fun x=>W x j)) (hp : SmoothLocalTest Ω p) :
    MemLp (fun x=>p x*hRe (u x) (W x)) 2 cubeLebesgue := by
  have R (j : Fin 2) : ContDiff ℝ ∞ (fun x=>(W x j).re) := Complex.reCLM.contDiff.comp (hW j)
  have I (j : Fin 2) : ContDiff ℝ ∞ (fun x=>(W x j).im) := Complex.imCLM.contDiff.comp (hW j)
  have r (j : Fin 2) := true_compact_test_mul_L2 (hp.mul_right (R j)) (h j).1
  have i (j : Fin 2) := true_compact_test_mul_L2 (hp.mul_right (I j)) (h j).2
  have e : (fun x=>p x*hRe (u x) (W x)) =
      ((fun x=>(p x*(W x 0).re)*(u x 0).re)+(fun x=>(p x*(W x 0).im)*(u x 0).im))+
      ((fun x=>(p x*(W x 1).re)*(u x 1).re)+(fun x=>(p x*(W x 1).im)*(u x 1).im)) := by
    funext x
    simp only [hRe,Pi.add_apply]
    ring
  rw [e]
  exact ((r 0).add (i 0)).add ((r 1).add (i 1))

set_option maxHeartbeats 1900000 in
theorem actual_Dirac_annihilator_compact_HMinusOne_source
    (Ω : Opens CubePoint) (u : CubePoint→Spin) (e : Spin)
    (V : Fin 3→CubePoint→Tangent) (B : CubePoint→SpinMat)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun x=>V i x j))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun x=>B x a b))
    (u₂ : writtenSpinLocalL2 Ω u)
    (D : written_weak_Dirac cubeLebesgue Ω (actualFrameDiracMatrix V) B u)
    (χ : CubePoint→ℝ) (hχ : SmoothLocalTest Ω χ) :
    let z := fun x=>χ x*hRe (u x) e
    ∃ f : CubePoint→ℝ,∃ F : Fin 3→CubePoint→ℝ,
      MemLp z 2 cubeLebesgue ∧ MemLp f 2 cubeLebesgue ∧ (∀ i,MemLp (F i) 2 cubeLebesgue) ∧
        ∀ p : CubePoint→ℝ,ContDiff ℝ ∞ p→
          (∫ x,chartDivergenceScalar (writtenSpinInverseGram V) p x*z x ∂cubeLebesgue)=
            ∫ x,firstOrderTestLoad f F p x ∂cubeLebesgue := by
  let A := actualFrameDiracMatrix V
  let M := writtenSpinInverseGram V
  let w := fun x=>hRe (u x) e
  let f := fun x=>hRe (u x) (writtenSpinLowerZero A B x e)
  let F := fun i x=>hRe (u x) (writtenSpinLowerOne V A B i x e)
  have hA := actualFrameDiracMatrix_smooth V hV
  have hM := writtenSpinInverseGram_smooth V hV
  have O (a : Fin 2) := writtenSpinLowerZero_smooth_fixed A B e hA hB a
  have I (i : Fin 3) (a : Fin 2) := writtenSpinLowerOne_smooth_fixed V A B e hV hA hB i a
  have P := actual_weak_Dirac_component_divergence_source V B u e hV hB
    (writtenSpinLocalL2_locallyIntegrable u₂) D
  let g := localizedScalarLoad M w f χ F
  let G := localizedDivergenceLoad M w χ F
  have u0 : MemLp (fun x=>χ x*w x) 2 cubeLebesgue :=
    actual_fixed_test_read_L2 u₂ (W:=fun _=>e) (fun _=>contDiff_const) hχ
  have u1 : MemLp (fun x=>χ x*f x) 2 cubeLebesgue := actual_fixed_test_read_L2 u₂ O hχ
  have u2 := true_L2_finset_sum Finset.univ (fun i x=>chartDirectional (cubeCoordinate i) χ x*F i x)
    (fun i _=>actual_fixed_test_read_L2 u₂ (I i) (hχ.directional (cubeCoordinate i)))
  have u3 : MemLp (fun x=>chartDivergenceScalar M χ x*w x) 2 cubeLebesgue :=
    actual_fixed_test_read_L2 u₂ (W:=fun _=>e) (fun _=>contDiff_const) (chart_divergence_test M hM hχ)
  refine ⟨g,G,u0,(u1.add u2).sub u3,fun i=>?_ ,fun p hp=>?_⟩
  · exact (actual_fixed_test_read_L2 u₂ (I i) hχ).sub
      (actual_fixed_test_read_L2 u₂ (W:=fun _=>e) (fun _=>contDiff_const)
        (chart_cutoffFluxWeight_test M hM hχ i))
  · exact actual_weak_chart_divergence_localization M hM w f χ F
      P.1 P.2.1 P.2.2.1 hχ P.2.2.2 p hp

#print axioms actual_Dirac_annihilator_compact_HMinusOne_source
end
end EMClassification.Tod3.SpinClifford
