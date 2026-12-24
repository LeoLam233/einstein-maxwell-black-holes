import integration_tod3.SpinActualLocalizedSourceL2
import integration_tod3.SpinActualPeriodicElliptic
import integration_tod3.SpinActualPeriodicAnnihilatorH1
import integration_tod3.SpinActualLocalH1Gradient

/-! Local H⁻¹→H¹ for any genuine scalar divergence equation in the
physical product chart. This is the common reusable induction step
for all coordinate derivatives of the original scalar Dirac-square
equations. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory SpinCompactness TopologicalSpace Tod4
open scoped ContDiff ENNReal BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
theorem actual_scalar_local_HMinusOne_H1
    (Ω W U : Opens CubePoint) (u f : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (WU : (U : Set CubePoint)⊆W) (WQ : (W : Set CubePoint)⊆actualOpenUnitCube)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sA : ∀ x∈Ω,∀ i j,A i j x=A j i x)
    (uL : MemLp u 2 (cubeLebesgue.restrict Ω)) (fL : MemLp f 2 (cubeLebesgue.restrict Ω))
    (FL : ∀ i,MemLp (F i) 2 (cubeLebesgue.restrict Ω))
    (D : weakChartDivergenceEquation cubeLebesgue Ω A u f F)
    (κ : ℝ) (κ₀ : 0<κ)
    (ell : ∀ x∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v)
    (χ η : CubePoint→ℝ) (hχ : SmoothLocalTest Ω χ) (hχW : tsupport χ⊆W)
    (rχ : ∀ x∈U,χ x=1)
    (hη : SmoothLocalTest Ω η) (aη : ∀ x,0≤η x) (bη : ∀ x,η x≤1)
    (δη : ℝ) (δη₀ : 0<δη) (δη₁ : δη<1)
    (Sη : tsupport η⊆periodInnerCell 1 δη) (rη : ∀ x∈W,η x=1) :
    ∃ G : Fin 3→CubePoint→ℝ,∀ i,
      MemLp (G i) 2 (cubeLebesgue.restrict U) ∧
        TestedWeakDerivative cubeLebesgue U (cubeCoordinate i) u (G i) := by
  let z := fun x=>χ x*u x
  let g := localizedScalarLoad A u f χ F
  let J := localizedDivergenceLoad A u χ F
  obtain ⟨mz,mg,mJ⟩ := actual_localized_source_slots_L2 A hA u f χ F uL fL FL hχ
  obtain ⟨sz,sg,sJ⟩ := actual_localized_divergence_support A hA u f χ F
    (show SmoothLocalTest W χ from ⟨hχ.1,hχ.2.1,hχW⟩)
  have I₀ := locallyIntegrableOn_of_locallyIntegrable_restrict (uL.locallyIntegrable (by norm_num))
  have I₁ := locallyIntegrableOn_of_locallyIntegrable_restrict (fL.locallyIntegrable (by norm_num))
  have I₂ (i : Fin 3) := locallyIntegrableOn_of_locallyIntegrable_restrict ((FL i).locallyIntegrable (by norm_num))
  have Eq := actual_weak_chart_divergence_localization A hA u f χ F I₀ I₁ I₂ hχ D
  let P := actualPeriodicElliptic 1 A η
  obtain ⟨pC,pP,pS,pK,pE,pR⟩ := actual_periodic_elliptic_extension (Ω:=Ω)
    1 δη one_pos δη₀ δη₁ A η (fun i j=>(hA i j).contDiffOn) sA hη aη bη Sη κ κ₀ ell
  have WQ' : (W : Set CubePoint)⊆cubeCell 0 0 0 1 := WQ.trans actualOpenUnitCube_in_cell
  have same (i j : Fin 3) : EqOn (A i j) (P i j) W :=
    fun x h=> (pR x (WQ' h) (rη x h) i j).symm
  have read := (actual_localized_HMinusOne_period_cell WQ' A P same z g J sz sg sJ Eq).1
  have zL : MemLp z 2 (actualCubePeriodMeasure 1) := mz.mono_measure Measure.restrict_le_self
  have gL : MemLp g 2 (actualCubePeriodMeasure 1) := mg.mono_measure Measure.restrict_le_self
  have JL (i : Fin 3) : MemLp (J i) 2 (actualCubePeriodMeasure 1) :=
    (mJ i).mono_measure Measure.restrict_le_self
  obtain ⟨y,c,YC⟩ :=
    actual_periodic_scalar_original_H1 P pC pP pS (min κ 1) pK pE z g J zL gL JL read
  let G := fun i x=>stationaryGraphCompleteGradient (actualPeriodicSmoothCore 1) y x i
  refine ⟨G,fun i=>?_⟩
  obtain ⟨l,d⟩ := actual_unitCube_H1_weak_gradient (WU.trans WQ) z zL y c YC i
  refine ⟨l,fun p hp=>?_⟩
  have R : (fun x=>chartDirectional (cubeCoordinate i) p x*z x)=
      fun x=>chartDirectional (cubeCoordinate i) p x*u x := by
    funext x
    by_cases h : x∈U
    · simp [z,rχ x h]
    · have e₀ := image_eq_zero_of_notMem_tsupport (f:=chartDirectional (cubeCoordinate i) p)
        (fun h₀=>h ((hp.directional (cubeCoordinate i)).2.2 h₀))
      rw [e₀,zero_mul,zero_mul]
  exact (d p hp).trans (congrArg Neg.neg (congrArg (fun q : CubePoint→ℝ=>∫ x,q x ∂cubeLebesgue) R))

#print axioms actual_scalar_local_HMinusOne_H1
end
end EMClassification.Tod3.SpinWeak
