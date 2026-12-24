import C30RSeatEndsTheWeightedMaxwellPotentialsOfTheActualDegenerateAngularScreenPayTheirOwnExactFluxAndItsPhysicalNonnegativeEnergyAtTheOriginalHorizonR2
import C30RSeatEndsTheIntrinsicAngularVorticityAndNativeFieldComponentsOnTheSameZeroSectionAreTheTrueTwoScreenRowsOfTheFourDimensionalGaussianR3

open Set Function Filter Matrix
open scoped Topology Manifold BigOperators ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "D" => originalNHNativeAngularDerivative

private theorem derivOfProduct (i:Fin 2)(f g:E→ℝ)(z:E)(hf:DifferentiableAt ℝ f z)(hg:DifferentiableAt ℝ g z):
 D i (fun y=>f y*g y) z=D i f z*g z+f z*D i g z:=by
 change fderiv ℝ (fun y=>f y*g y) z (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun y=>f y*g y) z=_ from (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
 simp only [originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring
private theorem derivOfSum (i:Fin 2)(f g:E→ℝ)(z:E)(hf:DifferentiableAt ℝ f z)(hg:DifferentiableAt ℝ g z):
 D i (fun y=>f y+g y) z=D i f z+D i g z:=by
 change fderiv ℝ (fun y=>f y+g y) z (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun y=>f y+g y) z=_ from (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv];rfl
private theorem derivOfDiff (i:Fin 2)(f g:E→ℝ)(z:E)(hf:DifferentiableAt ℝ f z)(hg:DifferentiableAt ℝ g z):
 D i (fun y=>f y-g y) z=D i f z-D i g z:=by
 change fderiv ℝ (fun y=>f y-g y) z (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun y=>f y-g y) z=_ from (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv];rfl

/-- K is the inverse angular metric *density*. Its Killing transport law,
including the Jacobian trace term, is exactly what is needed; neither angle
coordinates nor the individual entries of K have to be constant. -/
theorem the_gradient_density_of_the_Killing_derivative_on_the_actual_screen_is_its_original_Lie_flux_plus_one_exact_curl
 {O:Set E}(op:IsOpen O)(K:Fin 2→Fin 2→E→ℝ)(w:Fin 2→E→ℝ)(f:E→ℝ)
 (sk:∀i j,ContDiffOn ℝ ∞ (K i j) O)(sw:∀i,ContDiffOn ℝ ∞ (w i) O)(sf:ContDiffOn ℝ ∞ f O)(x:E)(hx:x∈O):
 let p:=fun i=>D i f
 let u:=fun z=>w 0 z*p 0 z+w 1 z*p 1 z
 let j:=fun (i:Fin 2) z=>K i 0 z*p 0 z+K i 1 z*p 1 z
 let curl:=fun z=>w 1 z*j 0 z-w 0 z*j 1 z
 let R:=fun (i:Fin 2) z=>K i 0 z*D 0 u z+K i 1 z*D 1 u z
 let div:=fun z=>D 0 (j 0) z+D 1 (j 1) z
 (∀i l,w 0 x*D 0 (K i l) x+w 1 x*D 1 (K i l) x+
    (D 0 (w 0) x+D 1 (w 1) x)*K i l x =
   K 0 l x*D 0 (w i) x+K 1 l x*D 1 (w i) x+K i 0 x*D 0 (w l) x+K i 1 x*D 1 (w l) x)→
 R 0 x=D 1 curl x+w 0 x*div x ∧ R 1 x= -D 0 curl x+w 1 x*div x:=by
 intro p u j curl R div law
 have diff{g:E→ℝ}(r:ContDiffOn ℝ ∞ g O):DifferentiableAt ℝ g x:=(r.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have sg(i:Fin 2):ContDiffOn ℝ ∞ (p i) O:=actual_chartPartial_smoothCoefficients f O op sf (actualNHScreenIx i)
 have sj(i:Fin 2):ContDiffOn ℝ ∞ (j i) O:=((sk i 0).mul (sg 0)).add ((sk i 1).mul (sg 1))
 have ub(i:Fin 2):D i u x=(D i (w 0) x*p 0 x+w 0 x*D i (p 0) x)+(D i (w 1) x*p 1 x+w 1 x*D i (p 1) x):=by
   dsimp only [u]
   rw [derivOfSum i (fun z=>w 0 z*p 0 z) (fun z=>w 1 z*p 1 z) x ((diff (sw 0)).mul (diff (sg 0))) ((diff (sw 1)).mul (diff (sg 1))),
       derivOfProduct _ _ _ _ (diff (sw 0)) (diff (sg 0)),derivOfProduct _ _ _ _ (diff (sw 1)) (diff (sg 1))]
 have jb(i k:Fin 2):D k (j i) x=(D k (K i 0) x*p 0 x+K i 0 x*D k (p 0) x)+(D k (K i 1) x*p 1 x+K i 1 x*D k (p 1) x):=by
   dsimp only [j]
   rw [derivOfSum k (fun z=>K i 0 z*p 0 z) (fun z=>K i 1 z*p 1 z) x ((diff (sk i 0)).mul (diff (sg 0))) ((diff (sk i 1)).mul (diff (sg 1))),
       derivOfProduct _ _ _ _ (diff (sk i 0)) (diff (sg 0)),derivOfProduct _ _ _ _ (diff (sk i 1)) (diff (sg 1))]
 have curlb(k:Fin 2):D k curl x=(D k (w 1) x*j 0 x+w 1 x*D k (j 0) x)-(D k (w 0) x*j 1 x+w 0 x*D k (j 1) x):=by
   dsimp only [curl]
   rw [derivOfDiff k (fun z=>w 1 z*j 0 z) (fun z=>w 0 z*j 1 z) x ((diff (sw 1)).mul (diff (sj 0))) ((diff (sw 0)).mul (diff (sj 1))),
       derivOfProduct _ _ _ _ (diff (sw 1)) (diff (sj 0)),derivOfProduct _ _ _ _ (diff (sw 0)) (diff (sj 1))]
 have sym:D 0 (p 1) x=D 1 (p 0) x:=Tod3.RestHarmonic.rest_scalar_second_derivatives_commute _ x ((sf.contDiffAt (op.mem_nhds hx)).of_le (by simp)) _ _
 constructor
 · simp only [R,div,ub,curlb,jb,j,sym]
   linear_combination -(p 0 x)*(law 0 0) - (p 1 x)*(law 0 1)
 · simp only [R,div,ub,curlb,jb,j,sym]
   linear_combination -(p 0 x)*(law 1 0) - (p 1 x)*(law 1 1)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_gradient_density_of_the_Killing_derivative_on_the_actual_screen_is_its_original_Lie_flux_plus_one_exact_curl
