import C30RSeatEndsTheActualChargedNearHorizonEquationsAndOneSolenoidalPositiveDensityGiveTheDivergenceOfItsShearAndTheCompleteMaterialDriftContractionWithoutAPrescribedCurvatureDerivativeR3
import C30RSeatEndsTheActualWeightedElectromagneticCurrentIsExactOnItsOwnAngularZeroSectionSoTheSamePhysicalWorkTermVanishesEvenAcrossTheVacuumLocusR3

open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryPrimitive Tod4 WedgeEdge Tod3.ChartCovariance
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- This already uses the angular derivatives of the *actual zero shear*,
never a normal derivative of an equation valid on the horizon alone. -/
theorem the_original_hamiltonian_gradient_and_the_original_Killing_derivative_of_the_angular_laplacian_follow_on_the_actual_zero_section_from_its_vanishing_two_physical_squares
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)
 (Γ:SpaceTimeModel→ℝ)(gs:ContDiffOn ℝ ∞ Γ U)(pos:∀z∈U,axisRead 1 z=0→0<Γ z)
 (einstein:∀z∈U,axisRead 1 z=0→∀i j,ricci A.metric z i j=2*emStress A.metric A.field z i j)
 (maxwell:∀z∈U,axisRead 1 z=0→∀i j k,exteriorDerivative (hodgeTwo A.metric A.field) z i j k=0)
 (closed:∀z∈U,axisRead 1 z=0→∀i j k,exteriorDerivative A.field z i j k=0)
 (B:Set (ℝ×ℝ))(bo:IsOpen B)(within:MapsTo chargedGaussianAngleInjection B U):
 let D:=originalNHNativeAngularDerivative
 let p:=fun i=>D i Γ
 let n:=actualNHScreenOneForm A.h₁ A.h₂
 let W:=fun i z=>p i z+Γ z*n i z
 let h:=fun i j z=>actualNHScreenInverse A.a A.b A.c z i j
 let S:=originalNHNativeSymmetricDerivative A W
 let E:=originalNHNativeCovectorDerivative A p
 let Δ:=fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*E i j z
 let a:=originalNHNativeNormSquare A W
 let Wv:=originalNHNativeRaised A W
 let divS:=fun b z=>∑i:Fin 2,∑j:Fin 2,h i j z*originalNHNativeTwoTensorDerivative A S i j b z
 let source:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ
 let L:=chargedGaussianAngleInjection
 let β:=actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ
 let Δ₀:=fun z=>Γ z*A.ψ z;let Δ₁:=fun z=>Γ z*β z
 let defB:=fun x=>(fun i=>D i Δ₁ x)-Δ₀ x • originalMaterialScreenStarLinear A.a A.b A.c x ((Γ x)⁻¹ • (fun i=>W i x))
 (∀z∈U,axisRead 1 z=0→(∑i:Fin 2,∑j:Fin 2,h i j z*S i j z)=0)→
 (∀y∈B,∀i j,S i j (L y)=0)→(∀y∈B,∀k,defB (L y) k=0)→
 ∀y∈B,let x:=L y;let WG:=∑k:Fin 2,Wv k x*p k x
 (∑b:Fin 2,Wv b x*D b Δ x)=0 ∧
 (∀b,D b (fun z=>(Δ z-a z/Γ z)/2) x= -source x*p b x+WG*W b x/(2*(Γ x)^2)):=by
 intro D p n W h S E Δ a Wv divS source L β Δ₀ Δ₁ defB trace zero zeroB
 have atL(y:ℝ×ℝ):axisRead 1 (L y)=0:=by simp [L,chargedGaussianAngleInjection,axisRead,eAxis]
 let d:=originalNHNativeCovectorDerivative A
 have ps(i:Fin 2):ContDiffOn ℝ ∞ (p i) U:=actual_chartPartial_smoothCoefficients Γ U op gs (actualNHScreenIx i)
 have ws(i:Fin 2):ContDiffOn ℝ ∞ (W i) U:=(ps i).add (gs.mul (A.screen_h_smooth i))
 have covSm(w:Fin 2→SpaceTimeModel→ℝ)(sm:∀i,ContDiffOn ℝ ∞ (w i) U)(i j:Fin 2):ContDiffOn ℝ ∞ (d w i j) U:=by
   change ContDiffOn ℝ ∞ (fun z=>D i (w j) z-∑k:Fin 2,actualNHScreenChristoffel A.a A.b A.c z k i j*w k z) U
   simp only [Fin.sum_univ_two]
   exact (actual_chartPartial_smoothCoefficients _ U op (sm j) _).sub (((A.screen_connection_smooth op 0 i j).mul (sm 0)).add ((A.screen_connection_smooth op 1 i j).mul (sm 1)))
 have ss(i j:Fin 2):ContDiffOn ℝ ∞ (S i j) U:=((covSm W ws i j).add (covSm W ws j i)).div_const _
 let ρ:=actualNHScreenDensity A.a A.b A.c
 have divj(y:ℝ×ℝ)(hy:y∈B):(∑k:Fin 2,D k (fun z=>ρ z*Wv k z) (L y))=0:=by
   let x:=L y
   have hW(k:Fin 2):DifferentiableAt ℝ (W k) x:=((ws k).contDiffAt (op.mem_nhds (within hy))).differentiableAt (by simp)
   have tr:=(the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op x (within hy) W hW).2.2
   change (∑i:Fin 2,D i (fun z=>ρ z*Wv i z) x)=ρ x*(∑i:Fin 2,∑j:Fin 2,h i j x*d W i j x) at tr
   have old:=trace x (within hy) (atL y)
   change (∑i:Fin 2,∑j:Fin 2,h i j x*((d W i j x+d W j i x)/2))=0 at old
   have sy:h 1 0 x=h 0 1 x:=rfl
   have zz:(∑i:Fin 2,∑j:Fin 2,h i j x*d W i j x)=0:=by simp only [Fin.sum_univ_two,sy] at old ⊢;linarith only [old]
   exact tr.trans (by rw [zz,mul_zero])
 have work:=the_actual_charged_energy_times_the_material_derivative_of_the_original_positive_density_vanishes_everywhere_on_its_own_screen_from_the_same_zero_Maxwell_rows A op Γ gs B bo within
   (fun y hy=>pos _ (within hy) (atL y)) (fun y hy=>⟨einstein _ (within hy) (atL y), closed _ (within hy) (atL y), maxwell _ (within hy) (atL y)⟩) zeroB divj
 intro y hy x WG
 have hx:x∈U:=within hy
 have z(i j:Fin 2):S i j x=0:=zero y hy i j
 have dz(i j k:Fin 2):D i (S j k) x=0:=by
   have q:=the_same_actual_angular_zero_section_identifies_both_tangential_derivatives_from_its_own_equal_germ (S j k) (fun _=>0) y (((ss j k).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)) (differentiableAt_const (0:ℝ)) (by filter_upwards [bo.mem_nhds hy] with t ht;exact zero t ht j k) i
   exact q.trans (by simp [originalNHNativeAngularDerivative,chartPartial])
 have DT(i j k:Fin 2):originalNHNativeTwoTensorDerivative A S i j k x=0:=by
   change D i (S j k) x-(∑l:Fin 2,(actualNHScreenChristoffel A.a A.b A.c x l i j*S l k x+actualNHScreenChristoffel A.a A.b A.c x l i k*S j l x))=0
   simp only [z,dz,mul_zero,add_zero,Finset.sum_const_zero,sub_zero]
 have div(b:Fin 2):divS b x=0:=by dsimp only [divS];simp only [DT,mul_zero,Finset.sum_const_zero]
 have raw:=the_original_limiting_electrovac_angular_metric_and_one_solenoidal_positive_density_pay_both_the_exact_gradient_of_the_density_hamiltonian_and_the_drift_contraction_of_its_shear_divergence A op Γ gs pos einstein maxwell trace x hx (atL y)
 have one:=raw.1;have two:=raw.2
 change (∑b:Fin 2,Wv b x*divS b x)=(∑i:Fin 2,Wv i x*D i Δ x)/2+source x*WG at two
 have w0:source x*WG=0:=work y hy
 simp only [div,mul_zero,Finset.sum_const_zero,w0,add_zero] at two
 refine ⟨by linarith only [two],?_⟩
 intro b
 change D b (fun z=>(Δ z-a z/Γ z)/2) x=_
 have h₀:=one b
 change D b (fun z=>(Δ z-a z/Γ z)/2) x=divS b x-(∑i:Fin 2,Wv i x*S i b x)/Γ x-source x*p b x+WG*W b x/(2*(Γ x)^2) at h₀
 simpa only [div,z,mul_zero,Finset.sum_const_zero,zero_div,sub_zero,zero_sub,neg_mul] using h₀
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_hamiltonian_gradient_and_the_original_Killing_derivative_of_the_angular_laplacian_follow_on_the_actual_zero_section_from_its_vanishing_two_physical_squares
