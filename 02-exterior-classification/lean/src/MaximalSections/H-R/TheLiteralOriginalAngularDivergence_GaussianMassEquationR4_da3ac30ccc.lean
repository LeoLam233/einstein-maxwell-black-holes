import C30RTod5TheLiteralChargedAngularScreenSuppliesItsSmoothTrueWeightedAdjointCoefficientsAndTheExactRawTwoColumnEquationR2
import C30RTod5TheActualCompactAdjointWeakIdentityIsTheSameDistributionalIntegralOfTheTrueAngularDivergenceR2
import C30RSeatEndsTheOriginalSolenoidalDensityEquationOnTheActualAngularPlaneAlonePaysTheTrueSpacetimeTraceOfTheWeightedHorizonShearR4

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge Tod3.Recovery Set Function Filter Topology
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "D" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "∂₀" => c30rTod5EuclideanAngularDerivative

/-- The rows from the true ADM angular labels are the exact weighted
raised drift in the original Gaussian chart. Taking divergence is just
the constant change between its two literal coordinate spellings. -/
theorem c30rTod5_the_literal_native_weighted_angular_divergence_is_the_original_gaussian_mass_divergence
    {U:Set D}(A:ActualSmoothNHWrittenData U)(O:Set E₂)(oo:IsOpen O)
    (f:E₂→ℝ)
    (principal:Fin 2→Fin 2→E₂→ℝ)(lower:Fin 2→E₂→ℝ)
    (as:∀k l,ContDiffOn ℝ ∞ (principal k l) O)(bs:∀k,ContDiffOn ℝ ∞ (lower k) O)
    (ar:∀x∈O,∀k l,principal k l x=c30rTod5NativeAngularWeightedPrincipal A k l x)
    (br:∀x∈O,∀k,lower k x=c30rTod5NativeAngularWeightedLower A k x)
    (fs:ContDiffOn ℝ ∞ f O)(y:Ω)(yO:c30rTod5WriteSameProductAngle y∈O):
    (∑k:Fin 2,fderiv ℝ (trueNativeGenuineHorizonAngularMassFlux A (f∘c30rTod5WriteSameProductAngle) k) y
        (trueChargedAngularBasis k))=
      c30rTod5ActualAngularNativeDivergenceOperator principal lower f (c30rTod5WriteSameProductAngle y) := by
  classical
  let F:=c30rTod5WriteSameProductAngle
  let K:=c30rTod5ReadSameProductAngle
  let ρ:=c30rTod5NativeAngularScreenRho A
  let Z:=fun y:Ω=>chargedGaussianAngleInjection y
  let J(i:Fin 2)(z:E₂):ℝ:=(∑l:Fin 2,principal i l z*∂₀ l f z)+lower i z*f z
  have axis(k:Fin 2):F (trueChargedAngularBasis k)=knActualAngularAxis k:=by
    fin_cases k <;> simp [F,c30rTod5WriteSameProductAngle,trueChargedAngularBasis]
  have row(k:Fin 2)(t:Ω)(T:F t∈O):trueNativeGenuineHorizonAngularMassFlux A (f∘F) k t=J k (F t):=by
    let g:=f∘F
    let η:=chargedNativePhysicalDriftOneForm A g t
    let z:=Z t
    let P:=c30rTod5NativeAngularWeightedPrincipal A
    let Q:=c30rTod5NativeAngularWeightedLower A
    have kt:K (F t)=t:=c30rTod5_read_write_same_product_angle t
    have deriv(k:Fin 2):fderiv ℝ g t (trueChargedAngularBasis k)=∂₀ k f (F t):=by
      have ht:=((fs.contDiffAt (oo.mem_nhds T)).differentiableAt (by simp)).hasFDerivAt.comp t F.hasFDerivAt
      rw [ht.fderiv,ContinuousLinearMap.comp_apply,axis k]
      rfl
    have η₀:η (1,0)=∂₀ 0 f (F t)+f (F t)*A.h₁ z:=by
      have h:=deriv 0
      change fderiv ℝ g t (1,0)=_ at h
      change fderiv ℝ g t (1,0)+f (F t)*(A.h₁ z*1+A.h₂ z*0)=_
      rw [h]
      ring
    have η₁:η (0,1)=∂₀ 1 f (F t)+f (F t)*A.h₂ z:=by
      have h:=deriv 1
      change fderiv ℝ g t (0,1)=_ at h
      change fderiv ℝ g t (0,1)+f (F t)*(A.h₁ z*0+A.h₂ z*1)=_
      rw [h]
      ring
    have dit:c30rTod5NativeAngularScreenDet A (F t)=gncScreenDet (A.a z) (A.b z) (A.c z):=by
      unfold c30rTod5NativeAngularScreenDet
      change gncScreenDet (A.a (Z (K (F t)))) (A.b (Z (K (F t)))) (A.c (Z (K (F t))))=_
      rw [kt]
    have dens:actualNHScreenDensity A.a A.b A.c z=ρ (F t):=by
      change Real.sqrt (gncScreenDet (A.a z) (A.b z) (A.c z))=Real.sqrt (c30rTod5NativeAngularScreenDet A (F t))
      rw [dit]
    have pr(k l:Fin 2):P k l (F t)=ρ (F t)*(if k=l then (if k=0 then A.c z else A.a z)/
      gncScreenDet (A.a z) (A.b z) (A.c z) else -A.b z/gncScreenDet (A.a z) (A.b z) (A.c z)):=by
      unfold P c30rTod5NativeAngularWeightedPrincipal
      change ρ (F t)*(if k=l then (if k=0 then A.c (Z (K (F t))) else A.a (Z (K (F t))))/
        c30rTod5NativeAngularScreenDet A (F t) else -A.b (Z (K (F t)))/c30rTod5NativeAngularScreenDet A (F t))=_
      rw [dit,kt]
    have qr(k:Fin 2):Q k (F t)=P k 0 (F t)*A.h₁ z+P k 1 (F t)*A.h₂ z:=by
      change P k 0 (F t)*A.h₁ (Z (K (F t)))+P k 1 (F t)*A.h₂ (Z (K (F t)))=_
      rw [kt]
    rw [show J k (F t)= (∑l:Fin 2,P k l (F t)*∂₀ l f (F t))+Q k (F t)*f (F t) by
      simp only [J,ar _ T,br _ T,P,Q],qr]
    have two:k=0∨k=1:=by fin_cases k <;> simp
    rcases two with hk|hk
    · subst k
      change actualNHScreenDensity A.a A.b A.c z*
        ((A.c z*η (1,0)-A.b z*η (0,1))/gncScreenDet (A.a z) (A.b z) (A.c z))=_
      rw [dens,η₀,η₁,Fin.sum_univ_two]
      simp only [pr,ite_true,ite_false,if_pos rfl,if_neg (show (0:Fin 2)≠1 by decide)] <;> ring
    · subst k
      change actualNHScreenDensity A.a A.b A.c z*
        ((A.a z*η (0,1)-A.b z*η (1,0))/gncScreenDet (A.a z) (A.b z) (A.c z))=_
      rw [dens,η₀,η₁,Fin.sum_univ_two]
      simp only [pr,ite_true,ite_false,if_pos rfl,if_neg (show (1:Fin 2)≠0 by decide)] <;> ring
  change (∑k:Fin 2,fderiv ℝ (trueNativeGenuineHorizonAngularMassFlux A (f∘F) k) y (trueChargedAngularBasis k))=
    ∑k:Fin 2,∂₀ k (J k) (F y)
  apply Finset.sum_congr rfl
  intro k _
  have g:trueNativeGenuineHorizonAngularMassFlux A (f∘F) k=ᶠ[𝓝 y](J k∘F):=
    by
    have h : ∀ᶠ t in 𝓝 y, F t ∈ O := (show ContinuousAt F y from F.continuous.continuousAt) (oo.mem_nhds yO)
    filter_upwards [h] with t ht
    exact row k t ht
  have JS:ContDiffAt ℝ ∞ (J k) (F y):=by
    refine (ContDiffAt.sum fun l _=>((as k l).contDiffAt (oo.mem_nhds yO)).mul ?_).add
      (((bs k).contDiffAt (oo.mem_nhds yO)).mul (fs.contDiffAt (oo.mem_nhds yO)))
    exact ((fs.contDiffAt (oo.mem_nhds yO)).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have d:=((JS.differentiableAt (by simp)).hasFDerivAt.comp y F.hasFDerivAt).fderiv
  rw [g.fderiv_eq (𝕜:=ℝ),d,ContinuousLinearMap.comp_apply,axis k]
  rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_native_weighted_angular_divergence_is_the_original_gaussian_mass_divergence