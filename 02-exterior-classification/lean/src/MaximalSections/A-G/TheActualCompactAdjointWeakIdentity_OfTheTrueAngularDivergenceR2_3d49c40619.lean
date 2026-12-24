import C30RTod5TheCompactActualAngularAdjointTestTransposesItsGenuineLocalDriftWithoutExtendingTheTrialAcrossABadChartBoundaryR3
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace EMClassification.Tod4
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff BigOperators
open Tod3.Recovery
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E₂" => LabelPlane
local notation "∂₀" => c30rTod5EuclideanAngularDerivative

def c30rTod5ActualAngularNativeDivergenceOperator
    (a:Fin 2→Fin 2→E₂→ℝ)(b:Fin 2→E₂→ℝ)(u:E₂→ℝ)(z:E₂):ℝ:=
  ∑i:Fin 2,∂₀ i (fun x=>(∑j:Fin 2,a i j x*∂₀ j u x)+b i x*u x) z

private theorem supportRightCut (u f:E₂→ℝ)(k:HasCompactSupport f):
    HasCompactSupport (fun z=>u z*f z):=by
  apply k.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport f)
  intro z Z
  apply subset_tsupport f
  intro zero
  exact Z (show u z*f z=0 by rw [show f z=0 from zero,mul_zero])

private theorem integralTrueAngularCompactDerivative (i:Fin 2)(u p:E₂→ℝ)
    (us:ContDiff ℝ ∞ u)(ps:ContDiff ℝ ∞ p)(pk:HasCompactSupport p):
    (∫ z,∂₀ i u z*p z)= -(∫ z,u z*∂₀ i p z):=by
  let v:=knActualAngularAxis i
  have dp:ContDiff ℝ ∞ (∂₀ i p):=(ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have du:ContDiff ℝ ∞ (∂₀ i u):=(us.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have dk:HasCompactSupport (∂₀ i p):=pk.fderiv_apply ℝ v
  have a:Integrable (fun z=>u z*∂₀ i p z):=
    (us.continuous.mul dp.continuous).integrable_of_hasCompactSupport (supportRightCut _ _ dk)
  have b:Integrable (fun z=>∂₀ i u z*p z):=
    (du.continuous.mul ps.continuous).integrable_of_hasCompactSupport (supportRightCut _ _ pk)
  have c:Integrable (fun z=>u z*p z):=
    (us.continuous.mul ps.continuous).integrable_of_hasCompactSupport (supportRightCut _ _ pk)
  have ibp:=integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ:=(volume:Measure E₂)) (B:=ContinuousLinearMap.mul ℝ ℝ) (f:=u) (f':=∂₀ i u)
      (g:=p) (g':=∂₀ i p) (v:=v) b a c
      (fun x _=>(us.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
      (fun x _=>(ps.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
  change (∫z,u z*∂₀ i p z)= -(∫z,∂₀ i u z*p z) at ibp
  linarith only [ibp]

/-- On the retained actual room, the compact adjoint tests of the
original scalar are exactly the tests of the literal divergence.
The cutoff extension is used only off the support of the test. -/
theorem c30rTod5_the_actual_compact_adjoint_tests_equal_the_true_local_written_angular_divergence
    (a:Fin 2→Fin 2→E₂→ℝ)(b:Fin 2→E₂→ℝ)
    (as:∀i j,ContDiff ℝ ∞ (a i j))(bs:∀i,ContDiff ℝ ∞ (b i))
    (O:Set E₂)(oo:IsOpen O)(sym:∀x∈O,∀i j,a i j x=a j i x)
    (u g p:E₂→ℝ)(gs:ContDiff ℝ ∞ g)(gu:EqOn g u O)
    (ps:ContDiff ℝ ∞ p)(pk:HasCompactSupport p)(pt:tsupport p⊆O):
    (∫ z in O,c30rTod5ActualAngularNativeDivergenceOperator a b u z*p z)=
      ∫ z in O,c30rTod5EuclideanAngularWeakOperator a b p z*u z := by
  classical
  let J(i:Fin 2)(x:E₂):ℝ:=(∑j,a i j x*∂₀ j g x)+b i x*g x
  let A:=c30rTod5EuclideanAngularWeakOperator a b p
  let E(x:E₂):ℝ:=(∑i:Fin 2,∑j:Fin 2,∂₀ i g x*(a i j x*∂₀ j p x))+
                  ∑i:Fin 2,∂₀ i p x*(b i x*g x)
  have Js(i:Fin 2):ContDiff ℝ ∞ (J i):=
    (ContDiff.sum fun j _=>(as i j).mul ((gs.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const)).add ((bs i).mul gs)
  have rJ(i:Fin 2):Integrable (fun z=>∂₀ i (J i) z*p z):=
    ((((Js i).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous.mul ps.continuous).integrable_of_hasCompactSupport
      (supportRightCut _ _ pk)
  have qJ(i:Fin 2):Integrable (fun z=>J i z*∂₀ i p z):=
    ((Js i).continuous.mul ((ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous).integrable_of_hasCompactSupport
      (supportRightCut _ _ (pk.fderiv_apply ℝ (knActualAngularAxis i)))
  have Eg(z:E₂):∑i:Fin 2,J i z*∂₀ i p z=E z:=by
    by_cases Z:z∈O
    · simp only [J,E,Fin.sum_univ_two,sym z Z 1 0]
      ring
    · have h:=c30rTod5_the_actual_coordinate_test_differential_is_zero_away_from_its_true_written_support p z (fun h=>Z (pt h))
      simp [E,c30rTod5EuclideanAngularDerivative,h]
  have Aoff(z:E₂)(Z:z∉O):A z=0:=by
    have h:tsupport A⊆tsupport p:=
      (c30rTod5_the_whole_adjoint_angular_test_is_smooth_and_has_no_support_beyond_its_true_compact_test a b as bs p ps).2
    exact image_eq_zero_of_notMem_tsupport (fun x=>Z (pt (h x)))
  have left:(∫ z,c30rTod5ActualAngularNativeDivergenceOperator a b g z*p z)= -(∫ z,E z):=by
    calc
      _=(∑i:Fin 2,∫ z,∂₀ i (J i) z*p z):=by
        rw [←integral_finset_sum _ (fun i _=>rJ i)]
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        change (∑i:Fin 2,∂₀ i (J i) z)*p z=_
        rw [Finset.sum_mul]
      _= -(∑i:Fin 2,∫ z,J i z*∂₀ i p z):=by
        simp only [integralTrueAngularCompactDerivative _ _ _ (Js _) ps pk,Finset.sum_neg_distrib]
      _=_:=by
        rw [←integral_finset_sum _ (fun i _=>qJ i)]
        exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall Eg))
  have right: (∫ z,A z*g z)= -(∫ z,E z):=
    c30rTod5_the_same_physical_compact_angular_test_transposes_its_actual_energy_for_the_original_weak_density a b as bs g p gs ps pk
  have Lu(z:E₂)(Z:z∈O):c30rTod5ActualAngularNativeDivergenceOperator a b u z=
      c30rTod5ActualAngularNativeDivergenceOperator a b g z:=by
    have eq(i:Fin 2):(fun x=>(∑j:Fin 2,a i j x*∂₀ j u x)+b i x*u x)=ᶠ[𝓝 z] J i:=by
      filter_upwards [oo.eventually_mem Z] with x X
      have germ:u=ᶠ[𝓝 x]g:=(oo.eventually_mem X).mono (fun y Y=>(gu Y).symm)
      have deriv(j:Fin 2):∂₀ j u x=∂₀ j g x:=by
        unfold c30rTod5EuclideanAngularDerivative
        rw [germ.fderiv_eq (𝕜:=ℝ)]
      simp only [J,deriv,gu X]
    apply Finset.sum_congr rfl
    intro i _
    change (fderiv ℝ (fun x=>(∑j:Fin 2,a i j x*∂₀ j u x)+b i x*u x) z) (knActualAngularAxis i)=
      (fderiv ℝ (J i) z) (knActualAngularAxis i)
    rw [(eq i).fderiv_eq (𝕜:=ℝ)]
  have L:O.indicator (fun z=>c30rTod5ActualAngularNativeDivergenceOperator a b u z*p z)=
      (fun z=>c30rTod5ActualAngularNativeDivergenceOperator a b g z*p z):=by
    funext z
    by_cases Z:z∈O
    · rw [indicator_of_mem Z,Lu z Z]
    · rw [indicator_of_notMem Z,image_eq_zero_of_notMem_tsupport (fun h=>Z (pt h)),mul_zero]
  have R:O.indicator (fun z=>A z*u z)=(fun z=>A z*g z):=by
    funext z
    by_cases Z:z∈O
    · rw [indicator_of_mem Z,gu Z]
    · rw [indicator_of_notMem Z,Aoff z Z,zero_mul]
  change (∫ z in O,c30rTod5ActualAngularNativeDivergenceOperator a b u z*p z)=∫z in O,A z*u z
  rw [←integral_indicator oo.measurableSet,←integral_indicator oo.measurableSet,L,R]
  exact left.trans right.symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_compact_adjoint_tests_equal_the_true_local_written_angular_divergence