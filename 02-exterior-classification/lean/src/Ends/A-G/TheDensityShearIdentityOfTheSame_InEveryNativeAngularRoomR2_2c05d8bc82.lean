import C30RSeatEndsTheNativeDivergenceOfARaisedPhysicalScreenCovectorAndTheTrueProductWithItsAngularShearAreTheActualCoordinateFluxOfTheSameMeasuredArea
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

theorem the_true_angular_density_shear_flux_of_the_original_limiting_electrovac_has_divergence_equal_to_its_own_shear_square_plus_the_material_electromagnetic_work
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)
 (Γ:SpaceTimeModel→ℝ)(gs:ContDiffOn ℝ ∞ Γ U)(pos:∀z∈U,axisRead 1 z=0→0<Γ z)
 (einstein:∀z∈U,axisRead 1 z=0→∀i j,ricci A.metric z i j=2*emStress A.metric A.field z i j)
 (maxwell:∀z∈U,axisRead 1 z=0→∀i j k,exteriorDerivative (hodgeTwo A.metric A.field) z i j k=0):
 let D:=originalNHNativeAngularDerivative
 let p:=fun i=>D i Γ
 let n:=actualNHScreenOneForm A.h₁ A.h₂
 let W:=fun i z=>p i z+Γ z*n i z
 let h:=fun i j z=>actualNHScreenInverse A.a A.b A.c z i j
 let S:=originalNHNativeSymmetricDerivative A W
 let E:=originalNHNativeCovectorDerivative A p
 let Δ:=fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*E i j z
 let v:=originalNHNativeRaised A W
 let source:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ
 let ρ:=actualNHScreenDensity A.a A.b A.c
 let Q:=fun j (z:SpaceTimeModel)=>∑k:Fin 2,S j k z*v k z
 let Z:=fun i (z:SpaceTimeModel)=>ρ z*originalNHNativeRaised A Q i z-Δ z*(ρ z*v i z)/2
 (∀z∈U,axisRead 1 z=0→(∑i:Fin 2,∑j:Fin 2,h i j z*S i j z)=0)→
 ∀x∈U,axisRead 1 x=0→
 (∑i:Fin 2,D i (Z i) x)=ρ x*((∑i:Fin 2,∑j:Fin 2,∑k:Fin 2,∑l:Fin 2,h i j x*S j k x*h k l x*S i l x)+source x*(∑i:Fin 2,v i x*p i x)):=by
 intro D p n W h S E Δ v source ρ Q Z zero x hx ax
 let d:=originalNHNativeCovectorDerivative A
 let ds:=originalNHNativeTwoTensorDerivative A S
 have diff(f:SpaceTimeModel→ℝ)(fs:ContDiffOn ℝ ∞ f U):DifferentiableAt ℝ f x:=(fs.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have ps(i:Fin 2):ContDiffOn ℝ ∞ (p i) U:=actual_chartPartial_smoothCoefficients Γ U op gs (actualNHScreenIx i)
 have ws(i:Fin 2):ContDiffOn ℝ ∞ (W i) U:=(ps i).add (gs.mul (A.screen_h_smooth i))
 have hs(i j:Fin 2):ContDiffOn ℝ ∞ (h i j) U:=A.screen_inverse_entries_smooth i j
 have covSm(w:Fin 2→SpaceTimeModel→ℝ)(sm:∀i,ContDiffOn ℝ ∞ (w i) U)(i j:Fin 2):ContDiffOn ℝ ∞ (d w i j) U:=by
   change ContDiffOn ℝ ∞ (fun z=>D i (w j) z-∑k:Fin 2,actualNHScreenChristoffel A.a A.b A.c z k i j*w k z) U
   simp only [Fin.sum_univ_two]
   exact (actual_chartPartial_smoothCoefficients _ U op (sm j) _).sub (((A.screen_connection_smooth op 0 i j).mul (sm 0)).add ((A.screen_connection_smooth op 1 i j).mul (sm 1)))
 have es(i j:Fin 2):ContDiffOn ℝ ∞ (E i j) U:=covSm p ps i j
 have ss(i j:Fin 2):ContDiffOn ℝ ∞ (S i j) U:=((covSm W ws i j).add (covSm W ws j i)).div_const _
 have lap:ContDiffOn ℝ ∞ Δ U:=by
   let row:=fun i j (z:SpaceTimeModel)=>h i j z*E i j z
   have rs(i j:Fin 2):ContDiffOn ℝ ∞ (row i j) U:=(hs i j).mul (es i j)
   change ContDiffOn ℝ ∞ (fun z=>∑i:Fin 2,∑j:Fin 2,row i j z) U
   simp only [Fin.sum_univ_two];exact ((rs 0 0).add (rs 0 1)).add ((rs 1 0).add (rs 1 1))
 let V:=fun i (z:SpaceTimeModel)=>ρ z*v i z
 let R:=fun i (z:SpaceTimeModel)=>ρ z*originalNHNativeRaised A Q i z
 have rD:=diff ρ A.screen_volume_smooth
 have ΔD:=diff Δ lap
 have wd(i:Fin 2):DifferentiableAt ℝ (W i) x:=diff _ (ws i)
 obtain ⟨vd,_,vdiv⟩:=the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op x hx W wd
 obtain ⟨qd,qdiv⟩:=the_angular_flux_of_a_true_screen_tensor_applied_to_the_same_raised_material_drift_differentiates_both_genuine_factors A op x hx W wd S (fun i j=>diff _ (ss i j))
 have qr:=(the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op x hx Q qd).1
 have hs':h 1 0 x=h 0 1 x:=rfl
 have ss':S 1 0 x=S 0 1 x:=by change (d W 1 0 x+d W 0 1 x)/2=(d W 0 1 x+d W 1 0 x)/2;ring
 have tr:(∑i:Fin 2,∑j:Fin 2,h i j x*d W i j x)=0:=by
   have z:=zero x hx ax
   change (∑i:Fin 2,∑j:Fin 2,h i j x*((d W i j x+d W j i x)/2))=0 at z
   simp only [hs',Fin.sum_univ_two] at z ⊢;linarith only [z]
 have divV:(∑i:Fin 2,D i (V i) x)=0:=by
   change (∑i:Fin 2,D i (V i) x)=ρ x*(∑i:Fin 2,∑j:Fin 2,h i j x*d W i j x) at vdiv
   rw [vdiv,tr,mul_zero]
 let square:=∑i:Fin 2,∑j:Fin 2,∑k:Fin 2,∑l:Fin 2,h i j x*S j k x*h k l x*S i l x
 have sq:(∑i:Fin 2,∑j:Fin 2,∑k:Fin 2,∑l:Fin 2,h i j x*S j k x*h k l x*d W i l x)=square:=by
   let B:=fun i l=>∑j:Fin 2,∑k:Fin 2,h i j x*S j k x*h k l x
   have bs:B 1 0=B 0 1:=by simp only [B,Fin.sum_univ_two,hs',ss'];ring
   calc
    _=∑i:Fin 2,∑l:Fin 2,B i l*d W i l x:=by simp only [B,Fin.sum_univ_two];ring
    _=∑i:Fin 2,∑l:Fin 2,B i l*S i l x:=by
     change _=∑i:Fin 2,∑l:Fin 2,B i l*((d W i l x+d W l i x)/2)
     simp only [Fin.sum_univ_two,bs];ring
    _=square:=by simp only [B,square,Fin.sum_univ_two];ring
 let WG:=∑i:Fin 2,v i x*p i x
 have raw:=(the_original_limiting_electrovac_angular_metric_and_one_solenoidal_positive_density_pay_both_the_exact_gradient_of_the_density_hamiltonian_and_the_drift_contraction_of_its_shear_divergence A op Γ gs pos einstein maxwell zero x hx ax).2
 change (∑k:Fin 2,v k x*(∑i:Fin 2,∑j:Fin 2,h i j x*ds i j k x))=(∑i:Fin 2,v i x*D i Δ x)/2+source x*WG at raw
 change (∑i:Fin 2,D i (R i) x)=ρ x*((∑k:Fin 2,v k x*(∑i:Fin 2,∑j:Fin 2,h i j x*ds i j k x))+
  ∑i:Fin 2,∑j:Fin 2,∑k:Fin 2,∑l:Fin 2,h i j x*S j k x*h k l x*d W i l x) at qdiv
 rw [raw,sq] at qdiv
 have dd(i:Fin 2):D i (Z i) x=D i (R i) x-(D i Δ x*V i x+Δ x*D i (V i) x)/2:=by
   have rr:DifferentiableAt ℝ (R i) x:=rD.mul (qr i)
   have vv:DifferentiableAt ℝ (V i) x:=rD.mul (vd i)
   have rule:=(rr.hasFDerivAt.sub ((ΔD.hasFDerivAt.mul vv.hasFDerivAt).mul_const (2:ℝ)⁻¹)).fderiv
   change fderiv ℝ (fun z=>R i z-Δ z*V i z/2) x (eAxis (actualNHScreenIx i))=_
   simp only [div_eq_mul_inv]
   rw [show fderiv ℝ (fun z=>R i z-Δ z*V i z*(2:ℝ)⁻¹) x=_ from rule]
   simp only [D,originalNHNativeAngularDerivative,chartPartial,_root_.sub_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
 calc
  (∑i:Fin 2,D i (Z i) x)=(∑i:Fin 2,D i (R i) x)-((ρ x)*(∑i:Fin 2,v i x*D i Δ x)+Δ x*(∑i:Fin 2,D i (V i) x))/2:=by
    simp only [dd,Fin.sum_univ_two];change _=_;unfold V;ring
  _=_:=by rw [qdiv,divV,mul_zero,add_zero];change _=ρ x*(square+source x*WG);ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_angular_density_shear_flux_of_the_original_limiting_electrovac_has_divergence_equal_to_its_own_shear_square_plus_the_material_electromagnetic_work
