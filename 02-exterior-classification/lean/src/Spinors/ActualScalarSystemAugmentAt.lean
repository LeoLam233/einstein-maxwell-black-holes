import integration_tod3.SpinActualAugmentedScalarSystem
import integration_tod3.SpinActualUnitCubeNestedCutoffs

/-! One genuine higher-regularity step for a finite scalar-principal
system. Simultaneously obtain the first weak derivatives of every
component on a common smaller chart, then adjoin these exact
derivatives to the same elliptic system with smooth coefficients. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

set_option maxHeartbeats 2100000 in
theorem actual_scalar_system_augment_at
    {ι : Type*} [Fintype ι]
    (Ω : Opens CubePoint) (x : CubePoint) (xΩ : x∈Ω) (ΩQ : (Ω : Set CubePoint)⊆actualOpenUnitCube)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sA : ∀ y∈Ω,∀ i j,A i j y=A j i y)
    (κ : ℝ) (κ₀ : 0<κ)
    (ell : ∀ y∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v)
    (S : ActualScalarDivergenceSystem ι Ω A) :
    ∃ U : Opens CubePoint,x∈U ∧ (U : Set CubePoint)⊆Ω ∧
      ∃ g : Fin 3→ι→CubePoint→ℝ,
        (∀ k i,TestedWeakDerivative cubeLebesgue U (cubeCoordinate k) (S.u i) (g k i)) ∧
        ∃ T : ActualScalarDivergenceSystem (ScalarGradientSpecies ι) U A,
          T.u=augmentScalarState S.u g := by
  classical
  obtain ⟨Q⟩ := actual_unitCube_nested_cutoffs Ω x xΩ (ΩQ xΩ)
  let U := Q.U
  have UΩ : (U : Set CubePoint)⊆Ω := Q.UW.trans Q.WΩ
  have UM : cubeLebesgue.restrict U≤cubeLebesgue.restrict Ω := Measure.restrict_mono UΩ le_rfl
  have mF (a : ι) : MemLp (actualScalarRow (S.Z a) S.u) 2 (cubeLebesgue.restrict Ω) :=
    actualScalarRow_memLp ΩQ (S.Z a) S.u (fun j=>(S.zSmooth a j).continuous) S.mu
  have mG (a : ι) (k : Fin 3) :
      MemLp (actualScalarRow (S.F k a) S.u) 2 (cubeLebesgue.restrict Ω) :=
    actualScalarRow_memLp ΩQ (S.F k a) S.u (fun j=>(S.fSmooth k a j).continuous) S.mu
  have Gexist (a : ι) := actual_scalar_local_HMinusOne_H1 Ω Q.W U
    (S.u a) (actualScalarRow (S.Z a) S.u) (fun k=>actualScalarRow (S.F k a) S.u)
    Q.UW Q.WQ A hA sA (S.mu a) (mF a) (mG a) (S.equation a) κ κ₀ ell
    Q.χ Q.η Q.hχ Q.sχ Q.rχ Q.hη Q.pη Q.qη Q.δ Q.δ₀ Q.δ₁ Q.sη Q.rη
  choose d hd using Gexist
  let g := fun k a=>d a k
  have L (a : ι) : LocallyIntegrableOn (S.u a) U cubeLebesgue :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (((S.mu a).mono_measure UM).locallyIntegrable (by norm_num))
  have J (k : Fin 3) (a : ι) : LocallyIntegrableOn (g k a) U cubeLebesgue :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (((hd a k).1).locallyIntegrable (by norm_num))
  have wd (k : Fin 3) (a : ι) : TestedWeakDerivative cubeLebesgue U (cubeCoordinate k) (S.u a) (g k a) :=
    (hd a k).2
  have RowEq (a : ι) : weakChartDivergenceEquation cubeLebesgue U A (S.u a)
      (actualScalarRow (S.Z a) S.u) (fun k=>actualScalarRow (S.F k a) S.u) :=
    fun p hp=>S.equation a p ⟨hp.1,hp.2.1,hp.2.2.trans UΩ⟩
  have RowDeriv (k j : Fin 3) (a : ι) :
      TestedWeakDerivative cubeLebesgue U (cubeCoordinate k) (actualScalarRow (S.F j a) S.u)
        (scalarAugmentedFluxDerivativeRow S.F S.u g k j a) :=
    tested_weak_smooth_coefficient_row (cubeCoordinate k) (S.F j a) S.u (fun b=>g k b)
      (S.fSmooth j a) L (J k) (wd k)
  let TU := augmentScalarState S.u g
  let TZ := augmentScalarZero S.Z
  let TF := augmentScalarFlux A S.Z S.F
  have TU_L (v : ScalarGradientSpecies ι) : MemLp (TU v) 2 (cubeLebesgue.restrict U) := by
    rcases v with a|⟨k,a⟩
    · exact (S.mu a).mono_measure UM
    · exact (hd a k).1
  have TE (v : ScalarGradientSpecies ι) :
      weakChartDivergenceEquation cubeLebesgue U A (TU v) (actualScalarRow (TZ v) TU)
        (fun j=>actualScalarRow (TF j v) TU) := by
    rcases v with a|⟨k,a⟩
    · have Row₁ := actualAugmentedScalarRow_inl S.Z S.u g a
      have Row₂ := funext (fun j=>actualAugmentedScalarFlux_inl A S.Z S.F S.u g j a)
      change weakChartDivergenceEquation cubeLebesgue U A (S.u a)
        (actualScalarRow (augmentScalarZero S.Z (.inl a)) TU)
        (fun j=>actualScalarRow (augmentScalarFlux A S.Z S.F j (.inl a)) TU)
      rw [Row₁,Row₂]
      exact RowEq a
    · let H := fun j=>scalarAugmentedFluxDerivativeRow S.F S.u g k j a
      have KF (j : Fin 3) : LocallyIntegrableOn (H j) U cubeLebesgue := by
        have L₁ := actualScalarRow_memLp (UΩ.trans ΩQ)
          (fun b=>realAxisD k (S.F j a b)) S.u (fun b=>(smooth_chartDirectional (S.fSmooth j a b) _).continuous)
          (fun b=>(S.mu b).mono_measure UM)
        have L₂ := actualScalarRow_memLp (UΩ.trans ΩQ) (S.F j a) (fun b=>g k b)
          (fun b=>(S.fSmooth j a b).continuous) (fun b=>(hd b k).1)
        have E : H j=actualScalarRow (fun b=>realAxisD k (S.F j a b)) S.u+
            actualScalarRow (S.F j a) (fun b=>g k b) := by
          funext y
          simp only [H,scalarAugmentedFluxDerivativeRow,Finset.sum_add_distrib,actualScalarRow,Pi.add_apply]
        rw [E]
        exact locallyIntegrableOn_of_locallyIntegrable_restrict ((L₁.add L₂).locallyIntegrable (by norm_num))
      have fI : LocallyIntegrableOn (actualScalarRow (S.Z a) S.u) U cubeLebesgue :=
        locallyIntegrableOn_of_locallyIntegrable_restrict (((mF a).mono_measure UM).locallyIntegrable (by norm_num))
      have FI (j : Fin 3) : LocallyIntegrableOn (actualScalarRow (S.F j a) S.u) U cubeLebesgue :=
        locallyIntegrableOn_of_locallyIntegrable_restrict (((mG a j).mono_measure UM).locallyIntegrable (by norm_num))
      have α := actual_differentiate_weak_chart_divergence A hA (S.u a) (actualScalarRow (S.Z a) S.u)
        (fun j=>actualScalarRow (S.F j a) S.u) (fun l=>g l a) H k (L a) fI FI (fun l=>J l a) KF
        (fun l=>wd l a) (fun j=>RowDeriv k j a) (RowEq a)
      have Row₁ := actualAugmentedScalarZero_inr S.Z S.u g k a
      have Row₂ := funext (fun j=>actualAugmentedScalarFlux_inr A S.Z S.F S.u g k j a)
      change weakChartDivergenceEquation cubeLebesgue U A (g k a)
        (actualScalarRow (augmentScalarZero S.Z (.inr (k,a))) TU)
        (fun j=>actualScalarRow (augmentScalarFlux A S.Z S.F j (.inr (k,a))) TU)
      rw [Row₁,Row₂]
      exact α
  let T : ActualScalarDivergenceSystem (ScalarGradientSpecies ι) U A :=
    { u := TU
      Z := TZ
      F := TF
      mu := TU_L
      zSmooth := actual_augmented_zero_smooth S.Z S.zSmooth
      fSmooth := actual_augmented_flux_smooth A S.Z S.F hA S.zSmooth S.fSmooth
      equation := TE }
  exact ⟨U,Q.here,UΩ,g,wd,T,rfl⟩

#print axioms actual_scalar_system_augment_at
end
end EMClassification.Tod3.SpinWeak
