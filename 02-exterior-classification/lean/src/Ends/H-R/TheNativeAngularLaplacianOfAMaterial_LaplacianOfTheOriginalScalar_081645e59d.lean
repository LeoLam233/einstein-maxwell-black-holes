import C30RSeatEndsOnTheActualTwoDimensionalGaussianScreenTheKillingWriterCommutesWithTheWeightedScalarLaplacianByOneExplicitAntisymmetricFluxR2
import C30RSeatEndsVanishingOfTheSymmetricDerivativeOfTheSameRaisedAngularDriftIsExactlyWhatPreservesItsOriginalPhysicalInverseMetricDensityR4
import C30RSeatEndsTheActualWeightedElectromagneticCurrentIsExactOnItsOwnAngularZeroSectionSoTheSamePhysicalWorkTermVanishesEvenAcrossTheVacuumLocusR3

open Set Function Filter Matrix
open scoped Topology Manifold BigOperators ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "D" => originalNHNativeAngularDerivative

private theorem prodD (i:Fin 2)(f g:E→ℝ)(z:E)(hf:DifferentiableAt ℝ f z)(hg:DifferentiableAt ℝ g z):
 D i (fun y=>f y*g y) z=D i f z*g z+f z*D i g z:=by
 change fderiv ℝ (fun y=>f y*g y) z (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun y=>f y*g y) z=_ from (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
 simp only [originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring
private theorem addD (i:Fin 2)(f g:E→ℝ)(z:E)(hf:DifferentiableAt ℝ f z)(hg:DifferentiableAt ℝ g z):
 D i (fun y=>f y+g y) z=D i f z+D i g z:=by
 change fderiv ℝ (fun y=>f y+g y) z (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun y=>f y+g y) z=_ from (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv];rfl
private theorem negD (i:Fin 2)(f:E→ℝ)(z:E)(hf:DifferentiableAt ℝ f z):
 D i (fun y=> -f y) z= -D i f z:=by
 change fderiv ℝ (fun y=> -f y) z (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun y=> -f y) z=_ from hf.hasFDerivAt.neg.fderiv];rfl

/-- This is an equality of tangential divergences on the actual horizon.
No stationary extension of either vanishing law off the horizon is used. -/
theorem the_material_derivative_of_an_original_scalar_is_harmonic_on_the_actual_angular_zero_section_if_its_own_Laplacian_is_fixed_by_the_true_Killing_drift
 {O:Set E}(A:ActualSmoothNHWrittenData O)(op:IsOpen O)(w:Fin 2→E→ℝ)(ws:∀i,ContDiffOn ℝ ∞ (w i) O)
 (f:E→ℝ)(fs:ContDiffOn ℝ ∞ f O)(B:Set Y)(bo:IsOpen B)(inO:MapsTo chargedGaussianAngleInjection B O):
 let L:=chargedGaussianAngleInjection
 let ρ:=actualNHScreenDensity A.a A.b A.c
 let h:=fun i j (z:E)=>actualNHScreenInverse A.a A.b A.c z i j
 let K:=fun i j (z:E)=>ρ z*h i j z
 let v:=originalNHNativeRaised A w
 let p:=fun i=>D i f
 let Hs:=originalNHNativeCovectorDerivative A p
 let Δ:=fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*Hs i j z
 let u:=fun z=>v 0 z*p 0 z+v 1 z*p 1 z
 let R:=fun (i:Fin 2) z=>K i 0 z*D 0 u z+K i 1 z*D 1 u z
 (∀y∈B,∀i j,originalNHNativeSymmetricDerivative A w i j (L y)=0)→
 (∀y∈B,(∑i:Fin 2,v i (L y)*D i Δ (L y))=0)→
 ∀y∈B,D 0 (R 0) (L y)+D 1 (R 1) (L y)=0:=by
 intro L ρ h K v p Hs Δ u R zero invariant
 let j:=fun (i:Fin 2) z=>K i 0 z*p 0 z+K i 1 z*p 1 z
 let curl:=fun z=>v 1 z*j 0 z-v 0 z*j 1 z
 let m:=fun (i:Fin 2) z=>ρ z*v i z
 let grad:=originalNHNativeRaised A p
 have diff{z:E}(hz:z∈O){g:E→ℝ}(s:ContDiffOn ℝ ∞ g O):DifferentiableAt ℝ g z:=(s.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
 have hs(i j:Fin 2):ContDiffOn ℝ ∞ (h i j) O:=A.screen_inverse_entries_smooth i j
 have ks(i j:Fin 2):ContDiffOn ℝ ∞ (K i j) O:=A.screen_volume_smooth.mul (hs i j)
 have vs(i:Fin 2):ContDiffOn ℝ ∞ (v i) O:=by
   change ContDiffOn ℝ ∞ (fun z=>∑j:Fin 2,h i j z*w j z) O
   simp only [Fin.sum_univ_two];exact ((hs i 0).mul (ws 0)).add ((hs i 1).mul (ws 1))
 have ps(i:Fin 2):ContDiffOn ℝ ∞ (p i) O:=actual_chartPartial_smoothCoefficients f O op fs (actualNHScreenIx i)
 have js(i:Fin 2):ContDiffOn ℝ ∞ (j i) O:=((ks i 0).mul (ps 0)).add ((ks i 1).mul (ps 1))
 have cs:ContDiffOn ℝ ∞ curl O:=((vs 1).mul (js 0)).sub ((vs 0).mul (js 1))
 have dc(i:Fin 2):ContDiffOn ℝ ∞ (D i curl) O:=actual_chartPartial_smoothCoefficients _ O op cs (actualNHScreenIx i)
 have us:ContDiffOn ℝ ∞ u O:=((vs 0).mul (ps 0)).add ((vs 1).mul (ps 1))
 have ds(i:Fin 2):ContDiffOn ℝ ∞ (D i u) O:=actual_chartPartial_smoothCoefficients _ O op us (actualNHScreenIx i)
 have rs(i:Fin 2):ContDiffOn ℝ ∞ (R i) O:=((ks i 0).mul (ds 0)).add ((ks i 1).mul (ds 1))
 have ms(i:Fin 2):ContDiffOn ℝ ∞ (m i) O:=A.screen_volume_smooth.mul (vs i)
 have hess(i j:Fin 2):ContDiffOn ℝ ∞ (Hs i j) O:=by
   change ContDiffOn ℝ ∞ (fun z=>D i (p j) z-∑k:Fin 2,actualNHScreenChristoffel A.a A.b A.c z k i j*p k z) O
   simp only [Fin.sum_univ_two]
   exact (actual_chartPartial_smoothCoefficients _ O op (ps j) _).sub (((A.screen_connection_smooth op 0 i j).mul (ps 0)).add ((A.screen_connection_smooth op 1 i j).mul (ps 1)))
 have lap:ContDiffOn ℝ ∞ Δ O:=by
   dsimp only [Δ];simp only [Fin.sum_univ_two]
   exact (((hs 0 0).mul (hess 0 0)).add ((hs 0 1).mul (hess 0 1))).add (((hs 1 0).mul (hess 1 0)).add ((hs 1 1).mul (hess 1 1)))
 have jEq(i:Fin 2):j i=(fun z=>ρ z*grad i z):=by
   funext z
   change ρ z*h i 0 z*p 0 z+ρ z*h i 1 z*p 1 z=ρ z*(∑k:Fin 2,h i k z*p k z)
   rw [Fin.sum_univ_two];ring
 have read(y:Y)(hy:y∈B):
    R 0 (L y)=D 1 curl (L y)+m 0 (L y)*Δ (L y) ∧ R 1 (L y)= -D 0 curl (L y)+m 1 (L y)*Δ (L y):=by
   let z:=L y
   have hz:z∈O:=inO hy
   have kill:=the_same_vanishing_physical_shear_pays_both_the_true_screen_measure_preservation_and_the_density_Killing_transport_of_every_inverse_metric_entry A op z hz w (fun i=>diff hz (ws i)) (zero y hy)
   have base:=the_gradient_density_of_the_Killing_derivative_on_the_actual_screen_is_its_original_Lie_flux_plus_one_exact_curl op K v f ks vs fs z hz kill.2
   have orig:=(the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op z hz p (fun i=>diff hz (ps i))).2.2
   change (∑i:Fin 2,D i (fun t=>ρ t*grad i t) z)=ρ z*Δ z at orig
   have total:D 0 (j 0) z+D 1 (j 1) z=ρ z*Δ z:=by rw [jEq 0,jEq 1];simpa only [Fin.sum_univ_two] using orig
   change R 0 z=D 1 curl z+v 0 z*(D 0 (j 0) z+D 1 (j 1) z) ∧ R 1 z= -D 0 curl z+v 1 z*(D 0 (j 0) z+D 1 (j 1) z) at base
   rw [total] at base
   exact ⟨base.1.trans (by dsimp only [m,z];ring),base.2.trans (by dsimp only [m,z];ring)⟩
 intro y hy
 let x:=L y
 have hx:x∈O:=inO hy
 have local0:=the_same_actual_angular_zero_section_identifies_both_tangential_derivatives_from_its_own_equal_germ (R 0) (fun z=>D 1 curl z+m 0 z*Δ z) y (diff hx (rs 0)) ((diff hx (dc 1)).add ((diff hx (ms 0)).mul (diff hx lap))) (by filter_upwards [bo.mem_nhds hy] with t ht;exact (read t ht).1) 0
 have local1:=the_same_actual_angular_zero_section_identifies_both_tangential_derivatives_from_its_own_equal_germ (R 1) (fun z=> -D 0 curl z+m 1 z*Δ z) y (diff hx (rs 1)) ((diff hx (dc 0)).neg.add ((diff hx (ms 1)).mul (diff hx lap))) (by filter_upwards [bo.mem_nhds hy] with t ht;exact (read t ht).2) 1
 change D 0 (R 0) x=D 0 (fun z=>D 1 curl z+m 0 z*Δ z) x at local0
 change D 1 (R 1) x=D 1 (fun z=> -D 0 curl z+m 1 z*Δ z) x at local1
 have commute:D 0 (D 1 curl) x=D 1 (D 0 curl) x:=Tod3.RestHarmonic.rest_scalar_second_derivatives_commute _ x ((cs.contDiffAt (op.mem_nhds hx)).of_le (by simp)) _ _
 have zd:=(the_same_vanishing_physical_shear_pays_both_the_true_screen_measure_preservation_and_the_density_Killing_transport_of_every_inverse_metric_entry A op x hx w (fun i=>diff hx (ws i)) (zero y hy)).1
 change (∑i:Fin 2,D i (m i) x)=0 at zd
 have inv:=invariant y hy
 change (∑i:Fin 2,v i x*D i Δ x)=0 at inv
 simp only [Fin.sum_univ_two] at zd inv
 change D 0 (R 0) x+D 1 (R 1) x=0
 rw [local0,local1,addD 0 (D 1 curl) (fun z=>m 0 z*Δ z) x (diff hx (dc 1)) ((diff hx (ms 0)).mul (diff hx lap)),addD 1 (fun z=> -D 0 curl z) (fun z=>m 1 z*Δ z) x (diff hx (dc 0)).neg ((diff hx (ms 1)).mul (diff hx lap)),negD 1 (D 0 curl) x (diff hx (dc 0)),prodD 0 (m 0) Δ x (diff hx (ms 0)) (diff hx lap),prodD 1 (m 1) Δ x (diff hx (ms 1)) (diff hx lap),commute]
 change _+(D 0 (m 0) x*Δ x+ρ x*v 0 x*D 0 Δ x)+(-_+(D 1 (m 1) x*Δ x+ρ x*v 1 x*D 1 Δ x))=0
 linear_combination (Δ x)*zd+(ρ x)*inv
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_material_derivative_of_an_original_scalar_is_harmonic_on_the_actual_angular_zero_section_if_its_own_Laplacian_is_fixed_by_the_true_Killing_drift
