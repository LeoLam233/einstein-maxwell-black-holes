import C30RTod5TheTrueFirstOrderChargedAngularDriftAndTheActualTestDifferentialGiveTheSameContinuousPairingAcrossThePhysicalSurfaceR2
import C30RTod5TheActualPositiveAffineWritingOfAnAngularChartPreservesTheUnweightedPhysicalDriftPairingR2
import C30RTod5TheTwoPhysicalPositivePivotsOfAnActualAngularScreenPayItsFullStrictQuadraticForm
import C30RTod5TheActualEuclideanAngleWeakEquationMakesItsSamePhysicalDensitySmoothR3
import C30RSeatEndsTheRealEightChargedHorizonFieldsGenerateTheirOwnFinitePositiveAngularMeasureOnExactlyTheirSmallPhysicalGaussianRoomsR3

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge Tod3.Recovery Set Function Filter Topology
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E₂" => LabelPlane
local notation "Ω" => (ℝ×ℝ)
local notation "D" => SpaceTimeModel
local notation "∂" => c30rTod5EuclideanAngularDerivative

def c30rTod5NativeAngularScreenDet {O:Set D}(A:ActualSmoothNHWrittenData O)(z:E₂):ℝ:=
  let p:=chargedGaussianAngleInjection (c30rTod5ReadSameProductAngle z)
  gncScreenDet (A.a p) (A.b p) (A.c p)

def c30rTod5NativeAngularScreenRho {O:Set D}(A:ActualSmoothNHWrittenData O)(z:E₂):ℝ:=
  Real.sqrt (c30rTod5NativeAngularScreenDet A z)

def c30rTod5NativeAngularWeightedPrincipal {O:Set D}(A:ActualSmoothNHWrittenData O)(i j:Fin 2)(z:E₂):ℝ:=
  let p:=chargedGaussianAngleInjection (c30rTod5ReadSameProductAngle z)
  let d:=c30rTod5NativeAngularScreenDet A z
  let ρ:=c30rTod5NativeAngularScreenRho A z
  ρ*(if i=j then (if i=0 then A.c p else A.a p)/d else -A.b p/d)

def c30rTod5NativeAngularWeightedLower {O:Set D}(A:ActualSmoothNHWrittenData O)(i:Fin 2)(z:E₂):ℝ:=
  let p:=chargedGaussianAngleInjection (c30rTod5ReadSameProductAngle z)
  c30rTod5NativeAngularWeightedPrincipal A i 0 z*A.h₁ p+
    c30rTod5NativeAngularWeightedPrincipal A i 1 z*A.h₂ p

theorem c30rTod5_the_original_screen_density_matrix_and_drift_coefficients_are_smooth_and_strictly_elliptic_in_their_actual_room
    {U:Set D}(A:ActualSmoothNHWrittenData U)(O:Set E₂)
    (room:MapsTo (chargedGaussianAngleInjection∘c30rTod5ReadSameProductAngle) O U)
    (fp:∀z∈O,0<A.a (chargedGaussianAngleInjection (c30rTod5ReadSameProductAngle z))) :
    let a:=c30rTod5NativeAngularWeightedPrincipal A
    let b:=c30rTod5NativeAngularWeightedLower A
    (∀i j,ContDiffOn ℝ ∞ (a i j) O) ∧ (∀i,ContDiffOn ℝ ∞ (b i) O) ∧
    (∀i j z,a i j z=a j i z) ∧
    ∀z∈O,∀v:Fin 2→ℝ,v≠0→0<∑i,∑j,a i j z*v i*v j := by
  classical
  intro a b
  let Q:=chargedGaussianAngleInjection∘c30rTod5ReadSameProductAngle
  have sQ:ContDiff ℝ ∞ Q:=
    chargedGaussianAngleInjection.contDiff.comp c30rTod5ReadSameProductAngle.contDiff
  have s₀:=A.aC.comp sQ.contDiffOn room
  have s₁:=A.bC.comp sQ.contDiffOn room
  have s₂:=A.cC.comp sQ.contDiffOn room
  have dp(z:E₂)(Z:z∈O):0<c30rTod5NativeAngularScreenDet A z:=A.positive _ (room Z)
  have ds:ContDiffOn ℝ ∞ (c30rTod5NativeAngularScreenDet A) O:=
    (s₀.mul s₂).sub (s₁.pow 2)
  have ρs:ContDiffOn ℝ ∞ (c30rTod5NativeAngularScreenRho A) O:=
    ds.sqrt (fun z Z=>(dp z Z).ne')
  have as(i j:Fin 2):ContDiffOn ℝ ∞ (a i j) O:=by
    have nz(z:E₂)(Z:z∈O):c30rTod5NativeAngularScreenDet A z≠0:=(dp z Z).ne'
    fin_cases i <;> fin_cases j
    · exact ρs.mul (s₂.div ds nz)
    · exact ρs.mul (s₁.neg.div ds nz)
    · exact ρs.mul (s₁.neg.div ds nz)
    · exact ρs.mul (s₀.div ds nz)
  have bs(i:Fin 2):ContDiffOn ℝ ∞ (b i) O:=
    ((as i 0).mul (A.h₁C.comp sQ.contDiffOn room)).add ((as i 1).mul (A.h₂C.comp sQ.contDiffOn room))
  refine ⟨as,bs,?_,?_⟩
  · intro i j z
    fin_cases i <;> fin_cases j <;> rfl
  · intro z Z v vn
    let w:Ω:=(v 0,v 1)
    have wn:w≠0:=by
      intro h
      apply vn
      funext k
      fin_cases k
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    have p₀:=fp z Z
    have p₁:=dp z Z
    have p:=c30rTod5_the_same_positive_first_screen_slot_and_determinant_make_its_two_dimensional_quadratic_strict
      (A.a (Q z)) (A.b (Q z)) (A.c (Q z)) p₀ p₁
    let d:=c30rTod5NativeAngularScreenDet A z
    let ρ:=c30rTod5NativeAngularScreenRho A z
    have price:= (c30rTod5_the_actual_rescaled_screen_inverse_is_positive_and_reads_the_same_two_native_tangent_contractions
      1 (A.a (Q z)) (A.b (Q z)) (A.c (Q z)) (by norm_num) p).1 w wn
    change 0<c30rTod5ActualScreenDualPair (A.c (Q z)/(1^2*d)) (-A.b (Q z)/(1^2*d)) (A.a (Q z)/(1^2*d)) w w at price
    simp only [one_pow,one_mul] at price
    have eq:(∑i,∑j,a i j z*v i*v j)=ρ*c30rTod5ActualScreenDualPair
        (A.c (Q z)/d) (-A.b (Q z)/d) (A.a (Q z)/d) w w:=by
      simp [a,c30rTod5NativeAngularWeightedPrincipal,c30rTod5ActualScreenDualPair,Fin.sum_univ_two,
        Function.comp_apply,Q,ρ,d,w]
      ring
    rw [eq]
    exact mul_pos (Real.sqrt_pos.mpr p₁) price

/-- The principal-plus-drift test is the exact multiplication by the
actual density of dv on γ⁻¹(du+u h). Both coordinate axes are the old
physical columns, not a metric-normalized pair. -/
theorem c30rTod5_the_native_weighted_angular_adjoint_coefficients_pay_the_actual_raw_covector_pair
    {U:Set D}(A:ActualSmoothNHWrittenData U)(z:E₂)
    (room:chargedGaussianAngleInjection (c30rTod5ReadSameProductAngle z)∈U)
    (f g:E₂→ℝ)(fs:DifferentiableAt ℝ f z)(gs:DifferentiableAt ℝ g z):
    let a:=c30rTod5NativeAngularWeightedPrincipal A
    let b:=c30rTod5NativeAngularWeightedLower A
    let K:=c30rTod5ReadSameProductAngle
    let F:=c30rTod5WriteSameProductAngle
    c30rTod5NativeAngularScreenRho A z*c30rTod5OriginalChargedJetFirstOrderPair A (f∘F) (g∘F) (K z)=
      (∑i,∑j,∂ i f z*(a i j z*∂ j g z))+∑ i,∂ i g z*(b i z*f z) := by
  classical
  intro a b K F
  have fz:F (K z)=z:=c30rTod5_write_read_same_product_angle z
  have axis(i:Fin 2):F (if i=0 then ((1,0):Ω) else (0,1))=knActualAngularAxis i:=by
    fin_cases i <;> simp [F,c30rTod5WriteSameProductAngle]
  have dp:c30rTod5NativeAngularScreenDet A z≠0:=(A.positive _ room).ne'
  have line(h:E₂→ℝ)(hs:DifferentiableAt ℝ h z)(i:Fin 2):
      fderiv ℝ (h∘F) (K z) (if i=0 then ((1,0):Ω) else (0,1))=∂ i h z:=by
    have hd:DifferentiableAt ℝ h (F (K z)):=fz.symm ▸ hs
    have e:=hd.hasFDerivAt.comp (K z) F.hasFDerivAt
    rw [e.fderiv,ContinuousLinearMap.comp_apply,axis i,fz]
    rfl
  have f₀:=line f fs 0
  have f₁:=line f fs 1
  have g₀:=line g gs 0
  have g₁:=line g gs 1
  have ne:(1:Fin 2)≠0:=by decide
  simp only [ite_true,ne,ite_false] at f₀ f₁ g₀ g₁
  rw [c30rTod5_the_actual_raised_charged_drift_pairs_with_the_test_by_its_two_original_dual_metric_columns
    A (f∘F) (g∘F) (K z) dp]
  simp only [c30rTod5TruePairColumns, f₀,f₁,g₀,g₁,Function.comp_apply,fz]
  simp [a,b,c30rTod5NativeAngularWeightedPrincipal,c30rTod5NativeAngularWeightedLower,c30rTod5ActualScreenDualPair,
    c30rTod5NativeAngularScreenDet,F,K,Fin.sum_univ_two,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_screen_density_matrix_and_drift_coefficients_are_smooth_and_strictly_elliptic_in_their_actual_room
#print axioms EMClassification.Tod4.c30rTod5_the_native_weighted_angular_adjoint_coefficients_pay_the_actual_raw_covector_pair