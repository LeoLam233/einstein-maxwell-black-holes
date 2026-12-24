import C30RSeatEndsTheMagneticPartOfThePhysicalHorizonCurrentIsTheContractionOfTheOriginalFaradayAreaWithTheSameAngularDriftInEitherChartOrientationR2
import C30RSeatEndsTheTrueEinsteinAndMaxwellCurrentsOnOneOriginalAngularScreenPayOneSmoothExactDivergenceOfTheShearAndFieldSquaresWithNoResidualWork
open Set Filter Function Matrix
open scoped Topology ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

private theorem turn_columns (u:Fin 2→ℝ):actualNHScreenAlternation.transpose.mulVec u= ![-u 1,u 0]:=by
 funext i;fin_cases i
 · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
   change 0*u 0+(-1)*u 1= -u 1;ring
 · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
   change 1*u 0+0*u 1=u 0;ring

/-- The two components below are literally the same functions as in
the previously checked nonnegative-divergence equation.  Lowering their
vector index and removing the physical density gives a covector made
from the original angular tensors and the one chosen positive density. -/
theorem the_original_componentwise_physical_Einstein_and_Maxwell_angular_density_flux_has_exactly_the_Cartan_Faraday_covector_of_its_same_spacetime_screen
 {U:Set E}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(x:E)(hx:x∈U)(ax:axisRead 1 x=0)
 (einstein:∀i j,ricci A.metric x i j=2*emStress A.metric A.field x i j)
 (maxwell:∀i j k,exteriorDerivative (hodgeTwo A.metric A.field) x i j k=0)
 (Γ:E→ℝ)(gs:ContDiffOn ℝ ∞ Γ U):
 let D:=originalNHNativeAngularDerivative
 let p:=fun i=>D i Γ
 let n:=actualNHScreenOneForm A.h₁ A.h₂
 let W:=fun i z=>p i z+Γ z*n i z
 let h:=fun i j z=>actualNHScreenInverse A.a A.b A.c z i j
 let S:=originalNHNativeSymmetricDerivative A W
 let E₂:=originalNHNativeCovectorDerivative A p
 let Δ:=fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*E₂ i j z
 let v:=originalNHNativeRaised A W
 let source:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ
 let ρ:=actualNHScreenDensity A.a A.b A.c
 let Q:=fun j (z:SpaceTimeModel)=>∑k:Fin 2,S j k z*v k z
 let Z:=fun i (z:SpaceTimeModel)=>ρ z*originalNHNativeRaised A Q i z-Δ z*(ρ z*v i z)/2
 let β:=actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ
 let u:=fun z=>Γ z*A.ψ z;let w:=fun z=>Γ z*β z
 let f:=fun z=>Γ z*source z
 let m₁:=fun z=>(2:ℝ)*u z*D 1 w z-f z*(ρ z*v 0 z)
 let m₀:=fun z=>(2:ℝ)*u z*D 0 w z+f z*(ρ z*v 1 z)
 let C₀:=fun z=>Z 0 z-m₁ z;let C₁:=fun z=>Z 1 z+m₀ z
 let g:=actualNHScreenCov A.a A.b A.c x
 let a:=originalNHNativeNormSquare A W
 (∑i:Fin 2,∑j:Fin 2,h i j x*S i j x)=0 →
 ∀j:Fin 2,2*(g.mulVec ![C₀ x,C₁ x]) j=ρ x*(D j a x+
   (∑i:Fin 2,v i x*(D i (W j) x-D j (W i) x))+
   ((∑i:Fin 2,v i x*n i x)-2*Γ x*A.ellV x)*W j x+
   4*Γ x*A.ψ x*((∑i:Fin 2,v i x*A.field x (actualNHScreenIx i) (actualNHScreenIx j))+
     Γ x*(D j A.ψ x-A.ψ x*n j x))):=by
 intro D p n W h S E₂ Δ v source ρ Q Z β u w f m₁ m₀ C₀ C₁ g a sol j
 let I:=actualNHScreenInverse A.a A.b A.c x
 let star:=originalMaterialScreenStarLinear A.a A.b A.c x
 let dv:=fun k:Fin 2=>D k w x
 let qv:=fun k:Fin 2=>Q k x
 let vv:=fun k:Fin 2=>v k x
 let wv:=fun k:Fin 2=>W k x
 let Eps:=actualNHScreenAlternation.transpose
 have hp:0<ρ x:=Real.sqrt_pos.mpr (A.positive x hx)
 have gl(t:Fin 2→ℝ):g.mulVec (I.mulVec t)=t:=by
   rw [Matrix.mulVec_mulVec,actualNH_screen_physical_inverse_multiplies_same_metric A.a A.b A.c x (A.positive x hx).ne',Matrix.one_mulVec]
 have lv:g.mulVec vv=wv:=gl wv
 have lf:g.mulVec (Eps.mulVec dv)=ρ x • star dv:=by
   change _=ρ x • ((ρ x)⁻¹ • g.mulVec (Eps.mulVec dv))
   rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
 have qread(i:Fin 2):originalNHNativeRaised A Q i x=I.mulVec qv i:=rfl
 have cr:![C₀ x,C₁ x]=ρ x • I.mulVec qv+((f x-Δ x/2)*ρ x) • vv+
      (2*u x) • Eps.mulVec dv:=by
   rw [show Eps.mulVec dv= ![-dv 1,dv 0] from turn_columns dv]
   funext i;fin_cases i
   · change ρ x*originalNHNativeRaised A Q 0 x-Δ x*(ρ x*v 0 x)/2-(2*u x*D 1 w x-f x*(ρ x*v 0 x))=
       ρ x*(I.mulVec qv 0)+((f x-Δ x/2)*ρ x)*v 0 x+(2*u x)*(-D 1 w x)
     rw [qread];ring
   · change ρ x*originalNHNativeRaised A Q 1 x-Δ x*(ρ x*v 1 x)/2+(2*u x*D 0 w x+f x*(ρ x*v 1 x))=
       ρ x*(I.mulVec qv 1)+((f x-Δ x/2)*ρ x)*v 1 x+(2*u x)*D 0 w x
     rw [qread];ring
 have sym(i k:Fin 2):S i k x=S k i x:=by
   change (_+_)/2=(_+_)/2
   rw [add_comm]
 have data:=the_actual_native_shear_current_and_its_Hamiltonian_weight_are_read_in_the_same_physical_screen_by_the_drift_exterior_derivative_and_radial_Einstein_scalar A op x hx ax einstein maxwell Γ gs sol
 have first:2*qv j=D j a x+(∑i:Fin 2,v i x*(D i (W j) x-D j (W i) x)):=by
   have t:=data.1 j
   change 2*(∑i:Fin 2,S j i x*v i x)=_
   simpa only [fun i=>sym j i,mul_comm] using t
 have second:2*f x-Δ x=(∑i:Fin 2,v i x*n i x)-2*Γ x*A.ellV x:=by
   change 2*(Γ x*source x)-Δ x=_
   simpa only [mul_assoc] using data.2
 have third:star dv j=(∑i:Fin 2,v i x*A.field x (actualNHScreenIx i) (actualNHScreenIx j))+Γ x*(D j A.ψ x-A.ψ x*n j x):=
    the_angular_star_of_the_weighted_original_magnetic_scalar_is_the_intrinsic_contraction_of_the_real_Faraday_area_and_the_electric_drift_one_form A op x hx ax einstein maxwell Γ gs j
 rw [cr,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,gl,lv,lf,←first,←second,←third]
 change 2*(ρ x*qv j+((f x-Δ x/2)*ρ x)*wv j+2*(Γ x*A.ψ x)*(ρ x*star dv j))=
   ρ x*(2*qv j+(2*f x-Δ x)*wv j+4*Γ x*A.ψ x*star dv j)
 ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_componentwise_physical_Einstein_and_Maxwell_angular_density_flux_has_exactly_the_Cartan_Faraday_covector_of_its_same_spacetime_screen
