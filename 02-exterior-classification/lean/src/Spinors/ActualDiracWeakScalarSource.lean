import integration_tod3.SpinActualDiracScalarRead
import integration_tod3.SpinActualWeakDiracSquare
import integration_tod3.SpinActualWeakDivergenceLocalization

/-! A fixed real test component of the true weak Dirac annihilator
satisfies the actual scalar divergence equation with explicit
first-order source slots. The sources are just the same undifferentiated
spinor contracted against the actual smooth lower-order endomorphisms. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function MeasureTheory TopologicalSpace SpinWeak SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

theorem writtenSpinLowerZero_smooth_fixed
    (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat) (e : Spin)
    (hA : ∀ i a b,ContDiff ℝ ∞ (fun y=>A i y a b))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun y=>B y a b)) (a : Fin 2) :
    ContDiff ℝ ∞ (fun x=>writtenSpinLowerZero A B x e a) := by
  have EB (b : Fin 2) : ContDiff ℝ ∞ (fun x=>spinMatrixApply (B x) e b) :=
    spin_mat_smooth_apply B (fun _=>e) hB (fun _=>contDiff_const) b
  have EE (i : Fin 3) (b : Fin 2) : ContDiff ℝ ∞
      (fun x=>spinMatrixApply (fun c d=>complexDir i (fun y=>B y c d) x) e b) :=
    spin_mat_smooth_apply _ (fun _=>e) (fun c d=>complexDir_smooth _ (hB c d) i)
      (fun _=>contDiff_const) b
  simp only [writtenSpinLowerZero,Pi.add_apply,Finset.sum_apply]
  exact (complex_sum_smooth Finset.univ _
    (fun i _=>spin_mat_smooth_apply (A i) _ (hA i) (EE i) a)).add
      (spin_mat_smooth_apply B _ hB EB a)

theorem writtenSpinLowerOne_smooth_fixed
    (V : Fin 3→CubePoint→Tangent) (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat) (e : Spin)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun x=>V i x j))
    (hA : ∀ i a b,ContDiff ℝ ∞ (fun y=>A i y a b))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun y=>B y a b)) (k : Fin 3) (a : Fin 2) :
    ContDiff ℝ ∞ (fun x=>writtenSpinLowerOne V A B k x e a) := by
  have EB (b : Fin 2) : ContDiff ℝ ∞ (fun x=>spinMatrixApply (B x) e b) :=
    spin_mat_smooth_apply B (fun _=>e) hB (fun _=>contDiff_const) b
  have EA (b : Fin 2) : ContDiff ℝ ∞ (fun x=>spinMatrixApply (A k x) e b) :=
    spin_mat_smooth_apply (A k) (fun _=>e) (hA k) (fun _=>contDiff_const) b
  have EE (i : Fin 3) (b : Fin 2) : ContDiff ℝ ∞
      (fun x=>spinMatrixApply (fun c d=>complexDir i (fun y=>A k y c d) x) e b) :=
    spin_mat_smooth_apply _ (fun _=>e) (fun c d=>complexDir_smooth _ (hA k c d) i)
      (fun _=>contDiff_const) b
  have G (i : Fin 3) := complexDir_smooth _
    (Complex.ofRealCLM.contDiff.comp (writtenSpinInverseGram_smooth V hV i k)) i
  simp only [writtenSpinLowerOne,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact (((complex_sum_smooth Finset.univ _ (fun i _=>spin_mat_smooth_apply (A i) _ (hA i) (EE i) a)).add
    (spin_mat_smooth_apply (A k) _ (hA k) EB a)).add (spin_mat_smooth_apply B _ hB EA a)).add
    ((complex_sum_smooth Finset.univ _ (fun i _=>G i)).mul contDiff_const)

def writtenSpinLocallyIntegrable (μ : Measure CubePoint) (Ω : Opens CubePoint)
    (u : CubePoint→Spin) : Prop :=
  ∀ j,LocallyIntegrableOn (fun x=>(u x j).re) Ω μ ∧ LocallyIntegrableOn (fun x=>(u x j).im) Ω μ

theorem writtenSpin_hRe_locallyIntegrable {μ : Measure CubePoint} {Ω : Opens CubePoint}
    {u W : CubePoint→Spin} (hU : writtenSpinLocallyIntegrable μ Ω u)
    (hW : ∀ i,ContinuousOn (fun x=>W x i) Ω) :
    LocallyIntegrableOn (fun x=>hRe (u x) (W x)) Ω μ := by
  have R (i : Fin 2) : ContinuousOn (fun x=>(W x i).re) Ω :=
    Complex.continuous_re.comp_continuousOn (hW i)
  have I (i : Fin 2) : ContinuousOn (fun x=>(W x i).im) Ω :=
    Complex.continuous_im.comp_continuousOn (hW i)
  let L := Ω.isOpen.isLocallyClosed
  exact (((hU 0).1.mul_continuousOn (R 0) L).add ((hU 0).2.mul_continuousOn (I 0) L)).add
    (((hU 1).1.mul_continuousOn (R 1) L).add ((hU 1).2.mul_continuousOn (I 1) L))

theorem actual_spin_test_real_component {Ω : Opens CubePoint} {p : CubePoint→ℝ}
    (h : SmoothLocalTest Ω p) (e : Spin) :
    ActualSpinChartTest Ω (fun x=>(p x:ℂ) • e) := by
  intro a
  have H : ContDiff ℝ ∞ (fun x=>(p x:ℂ)*e a) :=
    (Complex.ofRealCLM.contDiff.comp h.1).mul contDiff_const
  have sub : tsupport (fun x=>(p x:ℂ)*e a)⊆tsupport p := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hh
    have P : p x=0 := image_eq_zero_of_notMem_tsupport hh
    exact hx (by change (p x:ℂ)*e a=0; rw [P,Complex.ofReal_zero,zero_mul])
  exact ⟨H,h.2.1.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans h.2.2⟩

theorem hRe_neg_right (u v : Spin) : hRe u (-v)= -hRe u v := by spin_components

set_option maxHeartbeats 1700000 in
theorem actual_weak_Dirac_component_divergence_source
    {μ : Measure CubePoint} {Ω : Opens CubePoint}
    (V : Fin 3→CubePoint→Tangent) (B : CubePoint→SpinMat) (u : CubePoint→Spin) (e : Spin)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun x=>V i x j))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun y=>B y a b))
    (hU : writtenSpinLocallyIntegrable μ Ω u)
    (D : written_weak_Dirac μ Ω (actualFrameDiracMatrix V) B u) :
    let A := actualFrameDiracMatrix V
    let w := fun x=>hRe (u x) e
    let f := fun x=>hRe (u x) (writtenSpinLowerZero A B x e)
    let F := fun i x=>hRe (u x) (writtenSpinLowerOne V A B i x e)
    LocallyIntegrableOn w Ω μ ∧ LocallyIntegrableOn f Ω μ ∧
      (∀ j,LocallyIntegrableOn (F j) Ω μ) ∧
      weakChartDivergenceEquation μ Ω (writtenSpinInverseGram V) w f F := by
  let A := actualFrameDiracMatrix V
  have hA := actualFrameDiracMatrix_smooth V hV
  let w := fun x=>hRe (u x) e
  let f := fun x=>hRe (u x) (writtenSpinLowerZero A B x e)
  let F := fun i x=>hRe (u x) (writtenSpinLowerOne V A B i x e)
  have Iw : LocallyIntegrableOn w Ω μ :=
    writtenSpin_hRe_locallyIntegrable (W:=fun _=>e) hU (fun _=>continuousOn_const)
  have If : LocallyIntegrableOn f Ω μ :=
    writtenSpin_hRe_locallyIntegrable hU
      (fun a=>(writtenSpinLowerZero_smooth_fixed A B e hA hB a).continuous.continuousOn)
  have IF (k : Fin 3) : LocallyIntegrableOn (F k) Ω μ :=
    writtenSpin_hRe_locallyIntegrable hU
      (fun a=>(writtenSpinLowerOne_smooth_fixed V A B e hV hA hB k a).continuous.continuousOn)
  refine ⟨Iw,If,IF,?_⟩
  intro p hp
  let z := fun y=>(p y:ℂ) • e
  have W := actual_weak_spin_dirac_squared_test V B u z hV hB D (actual_spin_test_real_component hp e)
  have read (x : CubePoint) : hRe (u x) (-writtenSpinDivergenceScalar V z x+
      (writtenSpinDiracLowerSquared A B z x+writtenSpinInverseGramDrift V z x)) =
      firstOrderTestLoad f F p x-chartDivergenceScalar (writtenSpinInverseGram V) p x*w x := by
    have L := written_spin_lower_fixed_component_load V A B (u x) e p hp.1 x
    change hRe (u x) (writtenSpinDiracLowerSquared A B z x+writtenSpinInverseGramDrift V z x)=_ at L
    rw [hRe_add_right,hRe_neg_right,L]
    have P := written_divergence_real_scalar_fixed V hV p hp.1 e x
    change writtenSpinDivergenceScalar V z x=_ at P
    rw [P,hRe_real_smul_right]
    unfold firstOrderTestLoad f F w
    ring
  have D₂ := (chart_divergence_test (writtenSpinInverseGram V) (writtenSpinInverseGram_smooth V hV) hp).integrable_mul Iw
  have G := local_firstOrderTestLoad_integrable hp If IF
  change (∫ x,hRe (u x) (-writtenSpinDivergenceScalar V z x+
      (writtenSpinDiracLowerSquared A B z x+writtenSpinInverseGramDrift V z x)) ∂μ)=0 at W
  rw [show (fun x=>hRe (u x) (-writtenSpinDivergenceScalar V z x+
      (writtenSpinDiracLowerSquared A B z x+writtenSpinInverseGramDrift V z x))) =
        (fun x=>firstOrderTestLoad f F p x-chartDivergenceScalar (writtenSpinInverseGram V) p x*w x)
      from funext read,integral_sub G D₂] at W
  exact (sub_eq_zero.mp W).symm

#print axioms actual_weak_Dirac_component_divergence_source
end
end EMClassification.Tod3.SpinClifford
