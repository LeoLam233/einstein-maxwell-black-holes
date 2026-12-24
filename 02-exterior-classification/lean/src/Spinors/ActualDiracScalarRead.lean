import integration_tod3.SpinActualDiracDivergence

/-! Extract the actual order-zero and order-one endomorphisms of
the written Dirac-square remainder. These are the coefficient
fields which act on the unchanged weak spinor after choosing a
fixed test component. -/
namespace EMClassification.Tod3.SpinClifford
open SpinWeak SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

def writtenSpinLowerZero (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat)
    (x : CubePoint) (w : Spin) : Spin :=
  (∑ i,spinMatrixApply (A i x) (spinMatrixApply (fun a b=>complexDir i (fun y=>B y a b) x) w))+
    spinMatrixApply (B x) (spinMatrixApply (B x) w)

def writtenSpinLowerOne (V : Fin 3→CubePoint→Tangent) (A : Fin 3→CubePoint→SpinMat)
    (B : CubePoint→SpinMat) (k : Fin 3) (x : CubePoint) (w : Spin) : Spin :=
  (∑ i,spinMatrixApply (A i x) (spinMatrixApply (fun a b=>complexDir i (fun y=>A k y a b) x) w))+
    spinMatrixApply (A k x) (spinMatrixApply (B x) w)+
    spinMatrixApply (B x) (spinMatrixApply (A k x) w)+
    (∑ i,complexDir i (fun y=>(writtenSpinInverseGram V i k y:ℂ)) x) • w

theorem writtenSpinInverseGramDrift_slots (V : Fin 3→CubePoint→Tangent)
    (z : CubePoint→Spin) (x : CubePoint) :
    writtenSpinInverseGramDrift V z x =
      ∑ k,(∑ i,complexDir i (fun y=>(writtenSpinInverseGram V i k y:ℂ)) x) • writtenSpinPartial k z x := by
  funext a
  simp only [writtenSpinInverseGramDrift,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_comm

theorem written_spin_lower_slots_exact (V : Fin 3→CubePoint→Tangent) (A : Fin 3→CubePoint→SpinMat)
    (B : CubePoint→SpinMat) (z : CubePoint→Spin) (x : CubePoint) :
    writtenSpinDiracLowerSquared A B z x+writtenSpinInverseGramDrift V z x =
      writtenSpinLowerZero A B x (z x)+
        ∑ k,writtenSpinLowerOne V A B k x (writtenSpinPartial k z x) := by
  unfold writtenSpinDiracLowerSquared writtenSpinLowerZero writtenSpinLowerOne writtenSpinDirac
  simp only [writtenSpinInverseGramDrift_slots,spinMatrixApply_add,spinMatrixApply_sum,
    Finset.sum_add_distrib]
  have E : (∑ i,∑ j,spinMatrixApply (A i x)
      (spinMatrixApply (fun a b=>complexDir i (fun y=>A j y a b) x) (writtenSpinPartial j z x))) =
      ∑ j,∑ i,spinMatrixApply (A i x)
        (spinMatrixApply (fun a b=>complexDir i (fun y=>A j y a b) x) (writtenSpinPartial j z x)) :=
    Finset.sum_comm
  rw [E]
  abel

theorem spinMatrixApply_smul (M : SpinMat) (c : ℂ) (w : Spin) :
    spinMatrixApply M (c • w)=c • spinMatrixApply M w := by
  funext b
  simp only [spinMatrixApply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem writtenSpinLowerZero_smul (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat)
    (x : CubePoint) (c : ℂ) (w : Spin) :
    writtenSpinLowerZero A B x (c • w)=c • writtenSpinLowerZero A B x w := by
  simp only [writtenSpinLowerZero,spinMatrixApply_smul,Finset.smul_sum,smul_add]

theorem writtenSpinLowerOne_smul (V : Fin 3→CubePoint→Tangent) (A : Fin 3→CubePoint→SpinMat)
    (B : CubePoint→SpinMat) (k : Fin 3) (x : CubePoint) (c : ℂ) (w : Spin) :
    writtenSpinLowerOne V A B k x (c • w)=c • writtenSpinLowerOne V A B k x w := by
  simp only [writtenSpinLowerOne,spinMatrixApply_smul,Finset.smul_sum,smul_add,smul_smul]
  congr 1
  rw [mul_comm]

theorem complexDir_real_cast (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p)
    (i : Fin 3) (x : CubePoint) :
    complexDir i (fun y=>(p y:ℂ)) x=(chartDirectional (cubeCoordinate i) p x:ℂ) := by
  have A := Complex.ofRealCLM.hasFDerivAt.comp x (hp.differentiable (by simp) x).hasFDerivAt
  change HasFDerivAt (fun y=>(p y:ℂ)) _ x at A
  unfold complexDir chartDirectional
  rw [A.fderiv]
  rfl

theorem complexDir_real_scalar_fixed (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p)
    (c : ℂ) (i : Fin 3) (x : CubePoint) :
    complexDir i (fun y=>(p y:ℂ)*c) x=(chartDirectional (cubeCoordinate i) p x:ℂ)*c := by
  have S : ContDiff ℝ ∞ (fun y=>(p y:ℂ)) := Complex.ofRealCLM.contDiff.comp hp
  have Z : complexDir i (fun _=>c) x=0 := by
    unfold complexDir
    rw [(hasFDerivAt_const c x).fderiv]
    rfl
  rw [complexDir_mul i S contDiff_const,complexDir_real_cast p hp,Z,mul_zero,add_zero]

theorem written_partial_real_scalar_fixed (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p)
    (e : Spin) (i : Fin 3) (x : CubePoint) :
    writtenSpinPartial i (fun y=>(p y:ℂ) • e) x=(chartDirectional (cubeCoordinate i) p x:ℂ) • e := by
  funext a
  exact complexDir_real_scalar_fixed p hp (e a) i x

theorem written_divergence_real_scalar_fixed
    (V : Fin 3→CubePoint→Tangent) (hV : ∀ i j,ContDiff ℝ ∞ (fun y=>V i y j))
    (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) (e : Spin) (x : CubePoint) :
    writtenSpinDivergenceScalar V (fun y=>(p y:ℂ) • e) x =
      (chartDivergenceScalar (writtenSpinInverseGram V) p x:ℂ) • e := by
  funext a
  simp only [writtenSpinDivergenceScalar,written_partial_real_scalar_fixed p hp,Pi.smul_apply,
    smul_eq_mul,chartDivergenceScalar,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let s := fun y=>writtenSpinInverseGram V i j y*chartDirectional (cubeCoordinate j) p y
  have S : ContDiff ℝ ∞ s :=
    (writtenSpinInverseGram_smooth V hV i j).mul (smooth_chartDirectional hp (cubeCoordinate j))
  have eq : (fun y=>(writtenSpinInverseGram V i j y:ℂ)*((chartDirectional (cubeCoordinate j) p y:ℂ)*e a)) =
      (fun y=>(s y:ℂ)*e a) := by
    funext y
    simp only [s,Complex.ofReal_mul,mul_assoc]
  rw [eq,complexDir_real_scalar_fixed s S]

theorem hRe_real_smul_right (u v : Spin) (c : ℝ) :
    hRe u ((c:ℂ) • v)=c*hRe u v := by spin_components

theorem hRe_add_right (u v w : Spin) :
    hRe u (v+w)=hRe u v+hRe u w := by spin_components

theorem hRe_sum_right {α : Type*} (S : Finset α) (u : Spin) (v : α→Spin) :
    hRe u (∑ i∈S,v i)=∑ i∈S,hRe u (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact by simp [hRe]
  | @insert i S hi IH => rw [Finset.sum_insert hi,Finset.sum_insert hi,hRe_add_right,IH]

theorem written_spin_lower_fixed_component_load
    (V : Fin 3→CubePoint→Tangent) (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat)
    (u e : Spin) (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) (x : CubePoint) :
    let z := fun y=>(p y:ℂ) • e
    hRe u (writtenSpinDiracLowerSquared A B z x+writtenSpinInverseGramDrift V z x) =
      p x*hRe u (writtenSpinLowerZero A B x e)+
        ∑ i,chartDirectional (cubeCoordinate i) p x*hRe u (writtenSpinLowerOne V A B i x e) := by
  dsimp only
  rw [written_spin_lower_slots_exact,hRe_add_right,hRe_sum_right]
  simp only [written_partial_real_scalar_fixed p hp,writtenSpinLowerZero_smul,writtenSpinLowerOne_smul,
    hRe_real_smul_right]

#print axioms written_spin_lower_slots_exact
#print axioms written_divergence_real_scalar_fixed
#print axioms written_spin_lower_fixed_component_load
end
end EMClassification.Tod3.SpinClifford
