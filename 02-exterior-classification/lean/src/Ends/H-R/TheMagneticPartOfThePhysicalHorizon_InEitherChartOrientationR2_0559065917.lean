import C30RSeatEndsTheActualChargedHorizonCurrentIsIntrinsicBeforeIntegratingBecauseItsTwoGeometricTermsUseOnlyTheDriftNormExteriorDerivativeAndRadialEinsteinScalarR2
import C30RSeatEndsTheWeightedMaxwellPotentialsOfTheActualDegenerateAngularScreenPayTheirOwnExactFluxAndItsPhysicalNonnegativeEnergyAtTheOriginalHorizonR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The orientation signs of the magnetic scalar and the angular star
cancel already in the physical Maxwell equation.  No orientation of
the angular atlas, independently glued pseudo-scalar, or vanishing
charge is needed to read the magnetic part of the same flux. -/
theorem the_angular_star_of_the_weighted_original_magnetic_scalar_is_the_intrinsic_contraction_of_the_real_Faraday_area_and_the_electric_drift_one_form
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(x:SpaceTimeModel)(hx:x∈U)(ax:axisRead 1 x=0)
 (einstein:∀i j,ricci A.metric x i j=2*emStress A.metric A.field x i j)
 (maxwell:∀i j k,exteriorDerivative (hodgeTwo A.metric A.field) x i j k=0)
 (Γ:SpaceTimeModel→ℝ)(gs:ContDiffOn ℝ ∞ Γ U):
 let D:=originalNHNativeAngularDerivative
 let h:=actualNHScreenOneForm A.h₁ A.h₂
 let W:=fun i z=>D i Γ z+Γ z*h i z
 let v:=originalNHNativeRaised A W
 let β:=actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ
 let w:=fun z=>Γ z*β z
 let star:=originalMaterialScreenStarLinear A.a A.b A.c x
 ∀i:Fin 2,star (fun j=>D j w x) i=
   (∑j:Fin 2,v j x*A.field x (actualNHScreenIx j) (actualNHScreenIx i))+
     Γ x*(D i A.ψ x-A.ψ x*h i x):=by
 intro D h W v β w star
 let ρ:=actualNHScreenDensity A.a A.b A.c x
 have det:=A.positive x hx
 have rp:0<ρ:=Real.sqrt_pos.mpr det
 have r2:ρ^2=gncScreenDet (A.a x) (A.b x) (A.c x):=Real.sq_sqrt det.le
 have diff{f:SpaceTimeModel→ℝ}(h:ContDiffOn ℝ ∞ f U):DifferentiableAt ℝ f x:=(h.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 let α:Fin 2→ℝ:=fun i=>D i β x-β x*h i x
 let η:Fin 2→ℝ:=fun i=>D i A.ψ x-A.ψ x*h i x
 have law:star α=η:=(A.actual_same_sourcefree_electrovac_produces_near_horizon_screen_equations op x hx ax einstein maxwell).2.2
 have prod(i:Fin 2):D i w x=Γ x*D i β x+β x*D i Γ x:=by
   change fderiv ℝ (fun z=>Γ z*β z) x (eAxis (actualNHScreenIx i))=_
   have df:=((diff gs).hasFDerivAt.mul (diff A.screen_magnetic_scalar_smooth).hasFDerivAt).fderiv
   rw [show fderiv ℝ (fun z=>Γ z*β z) x=_ from df]
   simp only [D,originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring
 have de:(fun i=>D i w x)=β x • (fun i=>W i x)+Γ x • α:=by
   funext i;change D i w x=β x*(D i Γ x+Γ x*h i x)+Γ x*(D i β x-β x*h i x)
   rw [prod];ring
 have contraction(i:Fin 2):β x*(star (fun j=>W j x) i)=
   ∑j:Fin 2,v j x*A.field x (actualNHScreenIx j) (actualNHScreenIx i):=by
   let cov:Fin 2→ℝ:=fun j=>W j x
   let inv:=actualNHScreenInverse A.a A.b A.c x
   have sy:inv 1 0=inv 0 1:=rfl
   have raised(j:Fin 2):v j x=∑k:Fin 2,inv j k*cov k:=rfl
   let q₀:Fin 2→ℝ:=![1,0]
   let q₁:Fin 2→ℝ:=![0,1]
   have law₀:actualNHScreenWedge (star cov) q₀= -ρ*(∑k:Fin 2,∑l:Fin 2,inv k l*cov k*q₀ l):=
     (the_star_of_the_genuine_positive_angular_metric_squares_to_minus_identity_and_its_wedge_with_the_original_one_form_is_minus_the_true_norm_times_the_actual_area A.a A.b A.c x det).2 cov q₀
   have law₁:actualNHScreenWedge (star cov) q₁= -ρ*(∑k:Fin 2,∑l:Fin 2,inv k l*cov k*q₁ l):=
     (the_star_of_the_genuine_positive_angular_metric_squares_to_minus_identity_and_its_wedge_with_the_original_one_form_is_minus_the_true_norm_times_the_actual_area A.a A.b A.c x det).2 cov q₁
   have s₀:star cov 0= -ρ*v 1 x:=by
     simp only [actualNHScreenWedge,Fin.sum_univ_two] at law₁
     change star cov 0*1-star cov 1*0= -ρ*((_*0+_*1)+(_*0+_*1)) at law₁
     rw [raised,Fin.sum_univ_two,sy]
     simpa only [mul_zero,mul_one,zero_add,sub_zero] using law₁
   have s₁:star cov 1=ρ*v 0 x:=by
     simp only [actualNHScreenWedge,Fin.sum_univ_two] at law₀
     change star cov 0*0-star cov 1*1= -ρ*((_*1+_*0)+(_*1+_*0)) at law₀
     rw [raised,Fin.sum_univ_two]
     simpa only [mul_zero,mul_one,add_zero,zero_sub,neg_mul,neg_inj,sy] using law₀
   have b:β x=A.ζ x/ρ:=rfl
   fin_cases i
   · rw [Fin.sum_univ_two,b]
     change (A.ζ x/ρ)*star cov 0=(v 0 x)*0+(v 1 x)*(-A.ζ x)
     rw [s₀];field_simp [rp.ne'];ring
   · rw [Fin.sum_univ_two,b]
     change (A.ζ x/ρ)*star cov 1=(v 0 x)*A.ζ x+(v 1 x)*0
     rw [s₁];field_simp [rp.ne'];ring
 intro i
 rw [de,map_add,map_smul,map_smul,law]
 change β x*star (fun j=>W j x) i+Γ x*η i=_
 rw [contraction]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_angular_star_of_the_weighted_original_magnetic_scalar_is_the_intrinsic_contraction_of_the_real_Faraday_area_and_the_electric_drift_one_form
