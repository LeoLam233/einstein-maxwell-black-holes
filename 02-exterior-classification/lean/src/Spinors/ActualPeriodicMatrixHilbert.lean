import integration_tod3.SpinActualPeriodCellPoincare
import integration_tod3.SpinActualPeriodicElliptic

/-! A genuine periodic matrix gives the corresponding Hilbert-space
gradient multiplier; the Euclidean bilinear pairing is literally the
same ordered coordinate sum from the manuscript. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

def periodGradBasis (i : Fin 3) : CubeGrad := EuclideanSpace.single i (1:ℝ)

def periodGradMatrixUnit (i j : Fin 3) : CubeGrad→L[ℝ] CubeGrad :=
  (innerSL ℝ (periodGradBasis j)).smulRight (periodGradBasis i)

def periodGradMatrix (A : Fin 3→Fin 3→CubePoint→ℝ) (x : CubePoint) : CubeGrad→L[ℝ] CubeGrad :=
  ∑ i,∑ j,(A i j x)•periodGradMatrixUnit i j

theorem inner_periodGradBasis (i : Fin 3) (u : CubeGrad) :
    inner ℝ (periodGradBasis i) u=u i := by
  simp [periodGradBasis,EuclideanSpace.inner_single_left]

theorem periodGradMatrix_pair (A : Fin 3→Fin 3→CubePoint→ℝ) (x : CubePoint) (u v : CubeGrad) :
    inner ℝ (periodGradMatrix A x u) v=∑ i,∑ j,A i j x*v i*u j := by
  simp only [periodGradMatrix,sum_apply,sum_inner,periodGradMatrixUnit,
    smul_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,inner_periodGradBasis,
    real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem periodGradMatrix_continuous (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,Continuous (A i j)) : Continuous (periodGradMatrix A) := by
  unfold periodGradMatrix
  exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>(hA i j).smul continuous_const))

theorem periodGradMatrix_energy (A : Fin 3→Fin 3→CubePoint→ℝ) (x : CubePoint)
    (κ : ℝ) (h : ∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v)
    (u : CubeGrad) : κ*‖u‖^2≤ inner ℝ (periodGradMatrix A x u) u := by
  rw [periodGradMatrix_pair,EuclideanSpace.real_norm_sq_eq]
  exact h (fun i=>u i)

theorem periodGradMatrix_bound (T : ℝ) (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,Continuous (A i j)) :
    ∃ M≥0,∀ᵐ x ∂actualCubePeriodMeasure T,‖periodGradMatrix A x‖≤M := by
  let K := (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) ×ˢ Icc (0:ℝ) T
  have cK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨M,hM⟩ := (cK.image (periodGradMatrix_continuous A hA).norm).bddAbove
  refine ⟨max M 0,le_max_right _ _,?_⟩
  change ∀ᵐ x ∂cubeLebesgue.restrict (cubeCell 0 0 0 T), _
  filter_upwards [ae_restrict_mem (μ:=cubeLebesgue)
    ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)] with x hx
  have hxK : x∈K :=
    ⟨⟨Ioc_subset_Icc_self (by simpa only [zero_add] using hx.1.1),
      Ioc_subset_Icc_self (by simpa only [zero_add] using hx.1.2)⟩,
      Ioc_subset_Icc_self (by simpa only [zero_add] using hx.2)⟩
  exact (hM ⟨x,hxK,rfl⟩).trans (le_max_left _ _)

def periodGradSource (F : Fin 3→CubePoint→ℝ) (x : CubePoint) : CubeGrad :=
  ∑ i,(F i x)•periodGradBasis i

theorem periodGradSource_pair (F : Fin 3→CubePoint→ℝ) (x : CubePoint) (v : CubeGrad) :
    inner ℝ (periodGradSource F x) v=∑ i,F i x*v i := by
  simp only [periodGradSource,sum_inner,real_inner_smul_left,inner_periodGradBasis]

theorem periodGradSource_memLp (T : ℝ) (F : Fin 3→CubePoint→ℝ)
    (mF : ∀ i,MemLp (F i) 2 (actualCubePeriodMeasure T)) :
    MemLp (periodGradSource F) 2 (actualCubePeriodMeasure T) := by
  have E : periodGradSource F=∑ i,fun x=>(F i x)•periodGradBasis i := by
    funext x
    simp [periodGradSource,Finset.sum_apply]
  rw [E]
  exact memLp_finsetSum' _ (fun i _ => ((ContinuousLinearMap.id ℝ ℝ).smulRight (periodGradBasis i)).lipschitzWith.comp_memLp (by simp) (mF i))

#print axioms periodGradMatrix_pair
#print axioms periodGradMatrix_energy
#print axioms periodGradMatrix_bound
#print axioms periodGradSource_memLp
end
end EMClassification.Tod3.SpinWeak
