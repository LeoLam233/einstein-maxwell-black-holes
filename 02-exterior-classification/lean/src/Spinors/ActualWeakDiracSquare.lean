import integration_tod3.SpinActualDiracDivergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The true chart Dirac operator acts on the same genuine compact
smooth test space. Applying the weak annihilator equation to the
Dirac derivative of the test derives the squared equation, with
the scalar divergence part and explicit lower jets. No second
weak derivative of the annihilator is presumed. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function MeasureTheory TopologicalSpace SpinWeak SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

def ActualSpinChartTest (Ω : Opens CubePoint) (z : CubePoint→Spin) : Prop :=
  ∀ a,ContDiff ℝ ∞ (fun x=>z x a) ∧ HasCompactSupport (fun x=>z x a) ∧
    tsupport (fun x=>z x a)⊆Ω

theorem written_spin_dirac_test_closed {Ω : Opens CubePoint}
    (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat) (z : CubePoint→Spin)
    (hA : ∀ i a b,ContDiff ℝ ∞ (fun y=>A i y a b))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun y=>B y a b))
    (hz : ActualSpinChartTest Ω z) :
    ActualSpinChartTest Ω (writtenSpinDirac A B z) := by
  let K := tsupport (fun x=>z x 0)∪tsupport (fun x=>z x 1)
  have cK : IsCompact K := (hz 0).2.1.union (hz 1).2.1
  have KΩ : K⊆Ω := union_subset (hz 0).2.2 (hz 1).2.2
  have Kb (b : Fin 2) : tsupport (fun x=>z x b)⊆K := by
    fin_cases b
    · exact subset_union_left
    · exact subset_union_right
  have H (j : Fin 3) (b : Fin 2) : ContDiff ℝ ∞ (fun x=>writtenSpinPartial j z x b) :=
    complexDir_smooth _ (hz b).1 j
  intro a
  have D : ContDiff ℝ ∞ (fun x=>writtenSpinDirac A B z x a) := by
    simp only [writtenSpinDirac,Pi.add_apply,Finset.sum_apply]
    exact (complex_sum_smooth Finset.univ _ (fun j _=>spin_mat_smooth_apply _ _ (hA j) (H j) a)).add
      (spin_mat_smooth_apply B z hB (fun b=>(hz b).1) a)
  have sub : tsupport (fun x=>writtenSpinDirac A B z x a)⊆K := by
    apply closure_minimal _ cK.isClosed
    intro x hx
    by_contra q
    have no (b : Fin 2) : x∉tsupport (fun x=>z x b) := fun V=>q (Kb b V)
    have z₀ (b : Fin 2) : z x b=0 := by
      change (fun y : CubePoint=>z y b) x=0
      exact image_eq_zero_of_notMem_tsupport (f:=fun y : CubePoint=>z y b) (x:=x) (no b)
    have zd (i : Fin 3) (b : Fin 2) : writtenSpinPartial i z x b=0 := by
      unfold writtenSpinPartial complexDir
      rw [fderiv_of_notMem_tsupport ℝ (no b)]
      rfl
    exact hx (by change writtenSpinDirac A B z x a=0; simp [writtenSpinDirac,spinMatrixApply,z₀,zd])
  exact ⟨D,cK.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans KΩ⟩

def written_weak_Dirac (μ : Measure CubePoint) (Ω : Opens CubePoint)
    (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat) (u : CubePoint→Spin) : Prop :=
  ∀ z,ActualSpinChartTest Ω z→∫ x,hRe (u x) (writtenSpinDirac A B z x) ∂μ=0

theorem actual_weak_spin_dirac_squared_test
    {μ : Measure CubePoint} {Ω : Opens CubePoint}
    (V : Fin 3→CubePoint→Tangent) (B : CubePoint→SpinMat) (u z : CubePoint→Spin)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun x=>V i x j))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun y=>B y a b))
    (Eq : written_weak_Dirac μ Ω (actualFrameDiracMatrix V) B u)
    (test : ActualSpinChartTest Ω z) :
    (∫ x,hRe (u x) (-writtenSpinDivergenceScalar V z x+
      (writtenSpinDiracLowerSquared (actualFrameDiracMatrix V) B z x+
        writtenSpinInverseGramDrift V z x)) ∂μ)=0 := by
  let A := actualFrameDiracMatrix V
  have hA (i : Fin 3) (a b : Fin 2) := actualFrameDiracMatrix_smooth V hV i a b
  have W := Eq (writtenSpinDirac A B z) (written_spin_dirac_test_closed A B z hA hB test)
  have H (x : CubePoint) := written_spin_dirac_square_divergence V B z hV hB (fun a=>(test a).1) x
  change (∫ x,hRe (u x) (writtenSpinDirac A B (writtenSpinDirac A B z) x) ∂μ)=0 at W
  refine (integral_congr_ae (ae_of_all μ (fun x=>?_))).trans W
  exact congrArg (hRe (u x)) (H x).symm

#print axioms actual_weak_spin_dirac_squared_test
end
end EMClassification.Tod3.SpinClifford
