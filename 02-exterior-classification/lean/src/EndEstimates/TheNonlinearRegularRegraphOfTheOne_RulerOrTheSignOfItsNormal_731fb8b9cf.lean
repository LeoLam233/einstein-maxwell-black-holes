import C30RTod5TheSameActualOldMaximalSectionRetainsItsMeasuredNormalAndGaugeInARegularTimeMixingSpacetimeRegraphR2
import C30RTod5TheActualWrittenMaximalRoofHasZeroGaugeForAnyNormalToTheSameThreeSpatialColumns
import C30RTod6OneActualMaximalFillingHasItsSameGeometricZeroGaugeAndTrueFutureNormalAtEveryRecenteredPositiveGravityAnnularPointWithoutAnotherMaximalityInput

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- A true regular spacetime regraph of the original punctured section
inherits zero maximal trace for the *normal written by its own regular graph*.
The two writers only have to agree on their actual germ. Neither an inverse
spatial Jacobian nor an independently chosen correspondence of normal signs is input. -/
theorem c30rTod6_a_genuine_time_mixing_regraph_of_the_true_punctured_maximal_immersion_has_its_own_regular_future_normal_and_zero_trace_without_a_separate_normal_or_inverse_Jacobian
 (G B:Cov2)(F:E→E)(R:V→V)(j N:V→E)(w:V→ℝ)(x:V)
 (O U:Set E)(Oo:IsOpen O)(Uo:IsOpen U)(fs:ContDiff ℝ ∞ F)(rs:ContDiffAt ℝ 2 R x)(js:ContDiffAt ℝ 2 j (R x))(ws:DifferentiableAt ℝ w x)
 (gc:∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) O)(bc:∀i k,ContDiffOn ℝ ∞ (fun z=>B z i k) U)
 (gd:∀z∈O,(G z).det≠0)(bd:∀z∈U,(B z).det≠0)(gy:∀z∈O,(G z).transpose=G z)(byr:∀z∈U,(B z).transpose=B z):
 let a:=R x;let z:=j a
 let jr:=actualGraphTiltedRepackImmersion w
 let y:=jr x
 let P:=actualGraphVerticalPhysicalSlope w
 let m:=fun v=>stationaryGraphNormalCoord B P (jr v)
 z∈O→y∈U→WrittenIsometryAt G B F z→jr=ᶠ[𝓝 x](F∘(j∘R))→
 IsUnit (actualGraphImmersionNativeH G j a).det→
 chartB G z (N a) (N a)= -1→(∀v,chartB G z (N a) (fderiv ℝ j a v)=0)→
 actualGraphImmersionMaximalGauge G j N a=0→
 (∃L:E≃L[ℝ]E,∀v u,chartB B y v u=graphMinkowskiPair (L v) (L u))→
 chartB B y (eAxis 0) (eAxis 0)<0→
 0<stationaryGraphPressure B P y ∧ chartB B y (m x) (m x)= -1 ∧
 (∀v,chartB B y (m x) (fderiv ℝ jr x v)=0) ∧ actualGraphImmersionMaximalGauge B jr m x=0:=by
 intro a z jr y P m zo yu isom same gram unit orth zero screen time
 let D:=fderiv ℝ R x
 let T:=fderiv ℝ F z
 let b:=T (N a)
 have pt:y=F z:=same.self_of_nhds
 have df:DifferentiableAt ℝ F z:=fs.differentiable (by simp) _
 have dv:DifferentiableAt ℝ j a:=js.differentiableAt (by norm_num)
 have dr:DifferentiableAt ℝ R x:=rs.differentiableAt (by norm_num)
 have dj:∀v:V,fderiv ℝ jr x v=T (fderiv ℝ j a (D v)):=by
   have c : fderiv ℝ jr x=fderiv ℝ (F∘(j∘R)) x := same.fderiv_eq
   rw [fderiv_comp x df (dv.comp x dr),fderiv_comp x dv dr] at c
   exact fun v=>congrArg (fun A:V→L[ℝ]E=>A v) c
 have inj:Function.Injective D:=by
   intro u v uv
   have eqr:fderiv ℝ jr x u=fderiv ℝ jr x v:=by rw [dj,dj,uv]
   rw [show fderiv ℝ jr x u=actualAxisRepack.symm (fderiv ℝ w x u,u) from actualGraph_same_tilted_repack_immersion_true_differential w x u ws,
     show fderiv ℝ jr x v=actualAxisRepack.symm (fderiv ℝ w x v,v) from actualGraph_same_tilted_repack_immersion_true_differential w x v ws] at eqr
   exact congrArg Prod.snd (actualAxisRepack.symm.injective eqr)
 let K:V≃ₗ[ℝ]V:=LinearEquiv.ofBijective D.toLinearMap ⟨inj,(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp inj⟩
 have rk:(actualSpatialJacobian R x).det≠0:=by
   rw [actualSpatialJacobian,actual_spatial_transfer_det]
   exact K.isUnit_det'.ne_zero
 have bu:chartB B y b b= -1:=by rw [pt];exact (isom.pair _ _).trans unit
 have bo(v:V):chartB B y b (fderiv ℝ jr x v)=0:=by
   rw [pt,dj];exact (isom.pair _ _).trans (orth _)
 obtain ⟨J,jj⟩:=screen
 have timeNe:(eAxis 0:E)≠0:=by intro bad;simpa only [bad,map_zero,ContinuousLinearMap.zero_apply,lt_self_iff_false] using time
 have nz:chartB B y b (eAxis 0)≠0:=by
   intro bad
   have pos:=actualGraph_minkowski_orthogonal_to_unit_timelike_positive (J b) (J (eAxis 0))
     ((jj b b).symm.trans bu) ((jj b (eAxis 0)).symm.trans bad)
     (fun eq=>timeNe (J.injective (eq.trans J.map_zero.symm)))
   rw [←jj] at pos
   exact (not_lt_of_ge pos.le) time
 obtain ⟨sg,ss,st⟩:∃c:ℝ,c*c=1 ∧ chartB B y (c • b) (eAxis 0)<0:=by
   by_cases h:chartB B y b (eAxis 0)<0
   · exact ⟨1,by norm_num,by simpa using h⟩
   · refine ⟨-1,by norm_num,?_⟩
     have hp:0<chartB B y b (eAxis 0):=lt_of_le_of_ne (le_of_not_gt h) (Ne.symm nz)
     simpa only [neg_smul,one_smul,map_neg,ContinuousLinearMap.neg_apply,neg_lt_zero] using hp
 have u':chartB B y (sg • b) (sg • b)= -1:=by
   simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,bu,←mul_assoc,ss,one_mul]
 have o'(v:V):chartB B y (sg • b) (fderiv ℝ jr x v)=0:=by
   simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,bo v,mul_zero]
 obtain ⟨press,normal,_⟩:=c30rTod5_the_true_unit_normal_on_the_actual_regraph_determines_its_regular_pressure_and_normal_literally
   B w x ws (sg • b) (byr y yu) (isUnit_iff_ne_zero.mpr (bd y yu)) u' o' (neg_pos.mpr st)
 let pushed:V→E:=fun v=>fderiv ℝ F (j (R v)) (N (R v))
 have near:∀ᶠ v in 𝓝 x,DifferentiableAt ℝ R v ∧ DifferentiableAt ℝ j (R v) ∧ DifferentiableAt ℝ F (j (R v)):=by
   have rr:=((rs.of_le (by norm_num):ContDiffAt ℝ 1 R x).eventually (by norm_num))
   have js':=dr.continuousAt.tendsto.eventually (((js.of_le (by norm_num):ContDiffAt ℝ 1 j a).eventually (by norm_num)))
   filter_upwards [rr,js'] with v vr vj
   exact ⟨vr.differentiableAt (by norm_num),vj.differentiableAt (by norm_num),fs.differentiable (by simp) _⟩
 have g:=c30rTod5_the_true_time_mixing_ambient_regraph_transports_the_same_original_maximal_gauge G B F R j N jr pushed x O U Oo Uo zo (pt ▸ yu) gc bc gd bd gy byr
   isom js rs near orth gram.ne_zero rk same rfl
 have nm:m x=sg • pushed x:=normal
 have nrm:m x=sg • b:=normal
 have pm:0<stationaryGraphPressure B P y:=by rw [press];exact sq_pos_of_pos (inv_pos.mpr (neg_pos.mpr st))
 have pg:=c30rTod5_the_actual_native_shape_trace_reads_only_the_same_pointwise_normal_coefficient B jr pushed m x sg nm
 exact ⟨pm,nrm.symm ▸ u',fun v=>nrm.symm ▸ o' v,by rw [pg,g,zero,mul_zero]⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_genuine_time_mixing_regraph_of_the_true_punctured_maximal_immersion_has_its_own_regular_future_normal_and_zero_trace_without_a_separate_normal_or_inverse_Jacobian
