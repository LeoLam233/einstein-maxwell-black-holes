import C30RTod5TheRoundedOriginalRindlerStationaryModelHasItsExactNativeRadialAndAngularBarrierFluxR3
import C30RTod5TheActualRindlerPowerGraphPaysBothQuantitativeMeanCurvatureMarginsOnItsOwnWholeFixedRatioAnnulusR4
import C30RTod5TheSameDegenerateRoundedStationaryModelHasExactlyTheOriginalRadialCurrentDerivativeAsItsCurvatureR7
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ang" => (ℝ×ℝ)

/-- The actual compensated two-normal coordinates have no angular normal
current.  The model screen and normal weight may vary with both original
angular coordinates, including at a moving launch angle. -/
theorem the_positive_gravity_model_in_its_compensated_angular_ratio_room_has_its_actual_full_four_divergence_given_by_the_original_power_graph_radial_flux
 (G:Cov2)(O:Set E)(OO:IsOpen O)(z:E)(Z:z∈O)(Γ:Ang→ℝ)(γ:Ang→Matrix (Fin 2) (Fin 2) ℝ)
 (κ b p a:ℝ)(kp:0<κ)
 (model:∀w∈O,let y:=c30rTod5DegenerateNativeAngle w;G w=c30rTod5RindlerStationaryPhysicalMatrix (Γ y) (κ*w 1) (γ y) 0)
 (live:∀w∈O,let y:=c30rTod5DegenerateNativeAngle w;0<Γ y ∧ 0<(γ y).det ∧ 0<w 1)
 (gD:MetricJetAt G z)(gI:MetricJetAt (fun w=>(G w)⁻¹) z)(gS:(G z).transpose=G z)
 (safe:0<1-κ^2*(z 1)^2*(c30rTod5ActualNondegenerateScaledPowerSlope b p a (z 1))^2):
 let θ:=c30rTod5DegenerateNativeAngle z
 let d:=Real.sqrt (γ θ).det
 let slope:=fun (w:E)(i:Ix3)=>if i=0 then c30rTod5ActualNondegenerateScaledPowerSlope b p a (w 1) else 0
 stationaryGraphPressure G slope z=(1-κ^2*(z 1)^2*(c30rTod5ActualNondegenerateScaledPowerSlope b p a (z 1))^2)/(Γ θ*κ^2*(z 1)^2) ∧
 chartVectorDivergence G (stationaryGraphNormalCoord G slope) z=deriv (c30rTod5ActualNondegenerateRadialDensityFlux (Γ θ) d κ b p a) (z 1)/(Γ θ*κ*(z 1)*d):=by
 intro θ d slope
 let ang:=c30rTod5DegenerateNativeAngle
 let B:=c30rTod5ActualNondegenerateScaledPowerSlope b p a
 let P:=fun r:ℝ=>1-κ^2*r^2*(B r)^2
 let fr:=c30rTod5ActualNondegenerateRadialDensityFlux (Γ θ) d κ b p a
 let F:=fun i:Ix3=>fun w:E=>stationaryGraphSpatialFlux G slope w i
 have gp:= (live z Z).1
 have detp:= (live z Z).2.1
 have rp:= (live z Z).2.2
 have br:DifferentiableAt ℝ B (z 1):=(Real.hasDerivAt_rpow_const (p:=p-1) (x:=z 1) (Or.inl rp.ne')).const_mul (-(b*p*a)) |>.differentiableAt
 have idD:DifferentiableAt ℝ (fun r:ℝ=>r) (z 1):=differentiableAt_id
 have Pz:DifferentiableAt ℝ P (z 1):=(differentiableAt_const (1:ℝ) : DifferentiableAt ℝ (fun _:ℝ=>(1:ℝ)) (z 1)).sub (((idD.pow 2).const_mul (κ^2)).mul (br.pow 2))
 have fp:DifferentiableAt ℝ fr (z 1):=by
    exact (((idD.pow 2).const_mul (d*Real.sqrt (Γ θ)*κ^2)).mul br).div (Pz.sqrt safe.ne') (Real.sqrt_pos.mpr safe).ne'
 let X:=axisRead 1
 have good:∀ᶠ w in 𝓝 z,w∈O ∧ 0<P (w 1):=Filter.Eventually.and (OO.mem_nhds Z) ((Pz.continuousAt.tendsto.comp (X.continuous.continuousAt)).eventually (lt_mem_nhds safe))
 have coords(i j:Ix4)(t:ℝ):normChartLine z (eAxis i) t j=z j+t*(if j=i then 1 else 0):=by simp [normChartLine,eAxis]
 have stay(i:Ix4):∀ᶠ t:ℝ in 𝓝 0,normChartLine z (eAxis i) t∈O ∧ 0<P (normChartLine z (eAxis i) t 1):=by
   have e:(normChartLine z (eAxis i)) 0=z:=by simp [normChartLine]
   have t:Tendsto (normChartLine z (eAxis i)) (𝓝 0) (𝓝 z):=by simpa only [e] using (normChartLine_jet z (eAxis i)).continuousAt.tendsto
   exact t.eventually good
 have reads(w:E)(inside:w∈O)(pv:0<P (w 1)):=c30rTod5_the_original_rindler_stationary_metric_reads_the_actual_weighted_radial_and_angular_barrier_current G slope w (Γ (ang w)) (κ*w 1) (B (w 1)) (γ (ang w)) 0
    (live w inside).1 (mul_pos kp (live w inside).2.2) (live w inside).2.1 (model w inside) (fun _=>rfl) (by simpa only [mul_pow] using pv)
 have ps:stationaryGraphPressure G slope z=P (z 1)/(Γ θ*κ^2*(z 1)^2):=by
   simpa only [θ,ang,mul_pow,←mul_assoc] using (reads z Z safe).1
 have pr:0<stationaryGraphPressure G slope z:=ps ▸ div_pos safe (by positivity)
 have ng:(G z).det<0:=by
   rw [model z Z,(c30rTod5_the_same_rindler_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns
       (Γ θ) (κ*z 1) (γ θ) 0 gp (mul_pos kp rp) detp).1]
   exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (by positivity))) detp
 have pd(i:Ix3):DifferentiableAt ℝ (fun w=>slope w i) z:=by
   by_cases h:i=0
   · subst i
     change DifferentiableAt ℝ (B ∘ (axisRead 1:E→ℝ)) z
     exact br.comp z (axisRead 1).differentiableAt
   · simpa [slope,h] using (differentiableAt_const (0:ℝ) : DifferentiableAt ℝ (fun _:E=>0) z)
 have fd(i:Ix3):DifferentiableAt ℝ (F i) z:=(chartVolume_differentiable G z gD ng).mul (stationaryGraphNormalCoord_differentiable G slope z gI pd pr i.succ)
 have stat:∀ᶠ t:ℝ in 𝓝 0,G (normChartLine z (eAxis 0) t)=G z ∧ slope (normChartLine z (eAxis 0) t)=slope z:=by
   filter_upwards [stay 0] with t ht
   have rw0:normChartLine z (eAxis 0) t 1=z 1:=by simp [coords]
   have aw:ang (normChartLine z (eAxis 0) t)=ang z:=by apply Prod.ext <;>simp [ang,c30rTod5DegenerateNativeAngle,coords]
   refine ⟨?_,?_⟩
   · rw [model _ ht.1,model z Z];change c30rTod5RindlerStationaryPhysicalMatrix (Γ (ang _)) (κ*_) (γ (ang _)) _=_;rw [aw,rw0]
   · funext i;simp only [slope,rw0]
 have rdF:fderiv ℝ (F 0) z (eAxis 1)=deriv fr (z 1):=by
   have alg:(F 0 ∘ normChartLine z (eAxis 1))=ᶠ[𝓝 (0:ℝ)] fun t=>fr (z 1+t):=by
     filter_upwards [stay 1] with t ht
     let w:=normChartLine z (eAxis 1) t
     have aw:ang w=θ:=by apply Prod.ext <;>simp [w,θ,ang,c30rTod5DegenerateNativeAngle,coords]
     have rr:w 1=z 1+t:=by simp [w,coords]
     change stationaryGraphSpatialFlux G slope w 0=fr (z 1+t)
     rw [(reads w ht.1 ht.2).2.2.1]
     dsimp only
     rw [aw,rr]
     unfold fr c30rTod5ActualNondegenerateRadialDensityFlux
     dsimp only [B,d]
     rw [mul_pow]
     ring
   have line:HasDerivAt (fun t:ℝ=>z 1+t) 1 0:=(hasDerivAt_id' (0:ℝ)).const_add (z 1)
   have f0:HasDerivAt fr (deriv fr (z 1)) (z 1+0):=by simpa using fp.hasDerivAt
   have hl:HasDerivAt (fun t:ℝ=>fr (z 1+t)) (deriv fr (z 1)) 0:=by simpa only [Function.comp_def,mul_one] using f0.comp 0 line
   exact (norm_chart_line_differentiates _ (eAxis 1) (fd 0)).unique (hl.congr_of_eventuallyEq alg)
 have af(i:Fin 2):fderiv ℝ (F i.succ) z=0:=by
   have h:F i.succ=ᶠ[𝓝 z] fun _=>0:=by filter_upwards [good] with w h;simpa using (reads w h.1 h.2).2.2.2 i
   rw [h.fderiv_eq]
   exact (hasFDerivAt_const (c:=(0:ℝ)) (𝕜:=ℝ) z).fderiv
 rw [stationaryGraphMeanCurvature_reads_actual_spatialDiv G slope z gD gS ng gI pd pr stat,Fin.sum_univ_three,(reads z Z safe).2.1]
 change _ ∧ (fderiv ℝ (F 0) z (eAxis 1)+fderiv ℝ (F 1) z (eAxis 2)+fderiv ℝ (F 2) z (eAxis 3))/(Γ θ*(κ*z 1)*d)=_
 have h₁:fderiv ℝ (F 1) z=0:=af 0
 have h₂:fderiv ℝ (F 2) z=0:=af 1
 rw [rdF,h₁,h₂]
 simp only [ContinuousLinearMap.zero_apply,add_zero,mul_assoc]
 exact ⟨by simpa only [P,B,mul_assoc] using ps,rfl⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_gravity_model_in_its_compensated_angular_ratio_room_has_its_actual_full_four_divergence_given_by_the_original_power_graph_radial_flux
