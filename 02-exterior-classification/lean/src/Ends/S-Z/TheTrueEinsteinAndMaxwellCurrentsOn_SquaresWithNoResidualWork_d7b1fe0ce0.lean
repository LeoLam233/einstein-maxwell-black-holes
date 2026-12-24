import C30RSeatEndsTheDensityShearIdentityOfTheSameOriginalChargedInnerEndIsTheActualDivergenceOfItsTrueMomentumFluxInEveryNativeAngularRoomR2
import C30RSeatEndsTheWeightedMaxwellPotentialsOfTheActualDegenerateAngularScreenPayTheirOwnExactFluxAndItsPhysicalNonnegativeEnergyAtTheOriginalHorizonR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

theorem the_two_genuine_source_currents_of_the_same_original_charged_horizon_make_a_single_smooth_angular_flux_whose_divergence_equals_the_sum_of_both_measured_squares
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
 let β:=actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ
 let u:=fun z=>Γ z*A.ψ z;let w:=fun z=>Γ z*β z
 let f:=fun z=>Γ z*source z
 let m₁:=fun z=>(2:ℝ)*u z*D 1 w z-f z*(ρ z*v 0 z)
 let m₀:=fun z=>(2:ℝ)*u z*D 0 w z+f z*(ρ z*v 1 z)
 let C₀:=fun z=>Z 0 z-m₁ z;let C₁:=fun z=>Z 1 z+m₀ z
 let B:=fun x=>(fun i=>D i w x)-u x • originalMaterialScreenStarLinear A.a A.b A.c x ((Γ x)⁻¹ • (fun i=>W i x))
 (∀z∈U,axisRead 1 z=0→(∑i:Fin 2,∑j:Fin 2,h i j z*S i j z)=0)→
 ContDiffOn ℝ ∞ C₀ U ∧ ContDiffOn ℝ ∞ C₁ U ∧
 ∀x∈U,axisRead 1 x=0→
 D 0 C₀ x+D 1 C₁ x=ρ x*((∑i:Fin 2,∑j:Fin 2,∑k:Fin 2,∑l:Fin 2,h i j x*S j k x*h k l x*S i l x)+2*(∑i:Fin 2,∑k:Fin 2,h i k x*B x i*B x k)):=by
 intro D p n W h S E Δ v source ρ Q Z β u w f m₁ m₀ C₀ C₁ B zero
 let d:=originalNHNativeCovectorDerivative A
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
 have vs(i:Fin 2):ContDiffOn ℝ ∞ (v i) U:=by
   change ContDiffOn ℝ ∞ (fun z=>∑j:Fin 2,h i j z*W j z) U
   simp only [Fin.sum_univ_two];exact ((hs i 0).mul (ws 0)).add ((hs i 1).mul (ws 1))
 have qs(i:Fin 2):ContDiffOn ℝ ∞ (Q i) U:=by
   change ContDiffOn ℝ ∞ (fun z=>∑j:Fin 2,S i j z*v j z) U
   simp only [Fin.sum_univ_two];exact ((ss i 0).mul (vs 0)).add ((ss i 1).mul (vs 1))
 have zs(i:Fin 2):ContDiffOn ℝ ∞ (Z i) U:=by
   have qq:ContDiffOn ℝ ∞ (fun z=>∑j:Fin 2,h i j z*Q j z) U:=by
     simp only [Fin.sum_univ_two];exact ((hs i 0).mul (qs 0)).add ((hs i 1).mul (qs 1))
   exact (A.screen_volume_smooth.mul qq).sub ((lap.mul (A.screen_volume_smooth.mul (vs i))).div_const _)
 have us:ContDiffOn ℝ ∞ u U:=gs.mul A.ψC
 have ws':ContDiffOn ℝ ∞ w U:=gs.mul A.screen_magnetic_scalar_smooth
 have fs:ContDiffOn ℝ ∞ f U:=gs.mul ((A.ψC.pow 2).add (A.screen_magnetic_scalar_smooth.pow 2))
 have ds(i:Fin 2):ContDiffOn ℝ ∞ (D i w) U:=actual_chartPartial_smoothCoefficients _ U op ws' _
 have both(i:Fin 2):ContDiffOn ℝ ∞ (fun z=>(2:ℝ)*u z*D i w z) U:=(contDiffOn_const.mul us).mul (ds i)
 have ms₁:ContDiffOn ℝ ∞ m₁ U:=(both 1).sub (fs.mul (A.screen_volume_smooth.mul (vs 0)))
 have ms₀:ContDiffOn ℝ ∞ m₀ U:=(both 0).add (fs.mul (A.screen_volume_smooth.mul (vs 1)))
 refine ⟨(zs 0).sub ms₁,(zs 1).add ms₀,?_⟩
 intro x hx ax
 have diff{q:SpaceTimeModel→ℝ}(sm:ContDiffOn ℝ ∞ q U):DifferentiableAt ℝ q x:=(sm.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have hs':h 1 0 x=h 0 1 x:=rfl
 have tr:(∑i:Fin 2,∑j:Fin 2,h i j x*d W i j x)=0:=by
   have z:=zero x hx ax
   change (∑i:Fin 2,∑j:Fin 2,h i j x*((d W i j x+d W j i x)/2))=0 at z
   simp only [hs',Fin.sum_univ_two] at z ⊢;linarith only [z]
 have divj:=(the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op x hx W (fun i=>diff (ws i))).2.2
 change (∑i:Fin 2,D i (fun z=>ρ z*v i z) x)=ρ x*(∑i:Fin 2,∑j:Fin 2,h i j x*d W i j x) at divj
 rw [tr,mul_zero] at divj
 have T:=the_true_angular_density_shear_flux_of_the_original_limiting_electrovac_has_divergence_equal_to_its_own_shear_square_plus_the_material_electromagnetic_work A op Γ gs pos einstein maxwell zero x hx ax
 have M:=the_genuine_old_charged_angular_metric_and_its_actual_two_weighted_maxwell_potentials_pay_the_whole_physical_curl_with_the_same_drift_work_and_its_true_error_energy A op Γ gs x hx ax (pos x hx ax) (einstein x hx ax) (maxwell x hx ax) divj
 let sq:=∑i:Fin 2,∑j:Fin 2,∑k:Fin 2,∑l:Fin 2,h i j x*S j k x*h k l x*S i l x
 let sqB:=∑i:Fin 2,∑k:Fin 2,h i k x*B x i*B x k
 let work:=source x*(∑i:Fin 2,v i x*p i x)
 change (∑i:Fin 2,D i (Z i) x)=ρ x*(sq+work) at T
 change D 0 m₁ x-D 1 m₀ x=ρ x*(work-2*sqB) at M
 have d₀:D 0 C₀ x=D 0 (Z 0) x-D 0 m₁ x:=by
   change fderiv ℝ (fun z=>Z 0 z-m₁ z) x _=_
   rw [show fderiv ℝ (fun z=>Z 0 z-m₁ z) x=_ from ((diff (zs 0)).hasFDerivAt.sub (diff ms₁).hasFDerivAt).fderiv];rfl
 have d₁:D 1 C₁ x=D 1 (Z 1) x+D 1 m₀ x:=by
   change fderiv ℝ (fun z=>Z 1 z+m₀ z) x _=_
   rw [show fderiv ℝ (fun z=>Z 1 z+m₀ z) x=_ from ((diff (zs 1)).hasFDerivAt.add (diff ms₀).hasFDerivAt).fderiv];rfl
 change D 0 C₀ x+D 1 C₁ x=ρ x*(sq+2*sqB)
 rw [d₀,d₁];rw [Fin.sum_univ_two] at T
 linear_combination T-M
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_genuine_source_currents_of_the_same_original_charged_horizon_make_a_single_smooth_angular_flux_whose_divergence_equals_the_sum_of_both_measured_squares
