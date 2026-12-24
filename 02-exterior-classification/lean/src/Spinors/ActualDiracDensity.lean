import integration_tod3.SpinActualWeakDiracSquare
import integration_tod3.SpinActualDiracScalarRead

/-! The true physical volume density can be put into the smooth
compact Dirac test, without changing the weak spinor or the first
order Clifford symbol. This is the exact bridge from the original
(ρ \ hRe(u,Dφ)) pairing to the plain chart measure used for the
scalar H⁻¹ equation. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function MeasureTheory TopologicalSpace SpinWeak SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

theorem spinMatrix_add_apply (A B : SpinMat) (z : Spin) :
    spinMatrixApply (A+B) z=spinMatrixApply A z+spinMatrixApply B z := by
  funext j
  simp only [spinMatrixApply,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem spinMatrix_smul_apply (c : ℂ) (A : SpinMat) (z : Spin) :
    spinMatrixApply (c • A) z=c • spinMatrixApply A z := by
  funext j
  simp only [spinMatrixApply,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem spinMatrix_sum_apply {ι : Type*} (T : Finset ι) (A : ι→SpinMat) (z : Spin) :
    spinMatrixApply (∑ i∈T,A i) z=∑ i∈T,spinMatrixApply (A i) z := by
  funext j
  simp only [spinMatrixApply,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

theorem actual_spin_test_real_mul {Ω : Opens CubePoint} {c : CubePoint→ℝ} {z : CubePoint→Spin}
    (hc : ContDiff ℝ ∞ c) (h : ActualSpinChartTest Ω z) :
    ActualSpinChartTest Ω (fun y=>(c y:ℂ) • z y) := by
  intro a
  have sub : tsupport (fun y=>(c y:ℂ)*z y a)⊆tsupport (fun y=>z y a) := tsupport_mul_subset_right
  exact ⟨(Complex.ofRealCLM.contDiff.comp hc).mul (h a).1,
    (h a).2.1.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans (h a).2.2⟩

theorem written_spin_partial_real_mul {c : CubePoint→ℝ} {z : CubePoint→Spin}
    (hc : ContDiff ℝ ∞ c) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) (i : Fin 3) (x : CubePoint) :
    writtenSpinPartial i (fun y=>(c y:ℂ) • z y) x=
      (chartDirectional (cubeCoordinate i) c x:ℂ) • z x+(c x:ℂ) • writtenSpinPartial i z x := by
  funext a
  exact (complexDir_mul i (Complex.ofRealCLM.contDiff.comp hc) (hz a) x).trans
    (congrArg (fun r : ℂ=>r*z x a+(c x:ℂ)*complexDir i (fun y=>z y a) x)
      (complexDir_real_cast c hc i x))

def densityAdjustedDiracLower (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat)
    (ρ c : CubePoint→ℝ) (x : CubePoint) : SpinMat :=
  B x+∑ i,(ρ x*chartDirectional (cubeCoordinate i) c x:ℝ) • A i x

theorem written_spin_density_cancel_point
    (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat) (ρ c : CubePoint→ℝ)
    (z : CubePoint→Spin) (hc : ContDiff ℝ ∞ c) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a))
    (x : CubePoint) (h : ρ x*c x=1) :
    (ρ x:ℂ) • writtenSpinDirac A B (fun y=>(c y:ℂ) • z y) x =
      writtenSpinDirac A (densityAdjustedDiracLower A B ρ c) z x := by
  have codec (M : SpinMat) (r : ℝ) : spinMatrixApply (r • M) (z x)=
      (r:ℂ) • spinMatrixApply M (z x) := by
    have q : (r • M)=((r:ℂ) • M) := by
      funext a b
      simp only [Pi.smul_apply,smul_eq_mul,Complex.real_smul]
    rw [q,spinMatrix_smul_apply]
  have hc' : (ρ x:ℂ)*(c x:ℂ)=1 := by exact_mod_cast h
  unfold writtenSpinDirac densityAdjustedDiracLower
  simp_rw [written_spin_partial_real_mul hc hz,spinMatrixApply_add,spinMatrixApply_smul,
    spinMatrix_add_apply,spinMatrix_sum_apply,codec]
  simp only [smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,hc',one_smul,Complex.ofReal_mul]
  abel

theorem spin_dirac_test_zero_outside {Ω : Opens CubePoint}
    (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat) (z : CubePoint→Spin)
    (h : ActualSpinChartTest Ω z) (x : CubePoint) (hx : x∉Ω) :
    writtenSpinDirac A B z x=0 := by
  have z₀ (a : Fin 2) : z x a=0 :=
    image_eq_zero_of_notMem_tsupport (f:=fun y : CubePoint=>z y a) (x:=x)
      (fun hy=>hx ((h a).2.2 hy))
  have zd (i : Fin 3) (a : Fin 2) : writtenSpinPartial i z x a=0 := by
    unfold writtenSpinPartial complexDir
    rw [fderiv_of_notMem_tsupport ℝ (fun hy=>hx ((h a).2.2 hy))]
    rfl
  funext a
  simp [writtenSpinDirac,spinMatrixApply,z₀,zd]

theorem actual_weighted_dirac_to_plain_chart
    {μ : Measure CubePoint} {Ω : Opens CubePoint}
    (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat) (ρ c : CubePoint→ℝ)
    (u : CubePoint→Spin) (hc : ContDiff ℝ ∞ c) (h : ∀ x∈Ω,ρ x*c x=1)
    (D : ∀ z,ActualSpinChartTest Ω z→∫ x,ρ x*hRe (u x) (writtenSpinDirac A B z x) ∂μ=0) :
    written_weak_Dirac μ Ω A (densityAdjustedDiracLower A B ρ c) u := by
  intro z hz
  let w := fun y=>(c y:ℂ) • z y
  have hw : ActualSpinChartTest Ω w := actual_spin_test_real_mul hc hz
  have Y := D w hw
  have R (x : CubePoint) : hRe (u x) (writtenSpinDirac A (densityAdjustedDiracLower A B ρ c) z x) =
      ρ x*hRe (u x) (writtenSpinDirac A B w x) := by
    by_cases hx : x∈Ω
    · have S := written_spin_density_cancel_point A B ρ c z hc (fun a=>(hz a).1) x (h x hx)
      change (ρ x:ℂ) • writtenSpinDirac A B w x=_ at S
      rw [←S,hRe_real_smul_right]
    · rw [spin_dirac_test_zero_outside A _ z hz x hx,spin_dirac_test_zero_outside A B w hw x hx]
      simp [hRe]
  exact (integral_congr_ae (ae_of_all _ R)).trans Y

#print axioms written_spin_density_cancel_point
#print axioms actual_weighted_dirac_to_plain_chart
end
end EMClassification.Tod3.SpinClifford
