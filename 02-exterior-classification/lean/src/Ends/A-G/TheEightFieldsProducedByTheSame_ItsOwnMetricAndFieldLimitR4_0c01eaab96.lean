import C30RSeatEndsTheTrueDegenerateGaussianMetricAndItsOwnFaradayFieldHaveUniformLinearNearHorizonLimitsForAllTwelveNormalizedPhysicalComponentsAndEveryScaledWordAtAllMaterialTimesR4
import C30RSeatEndsTheActualZeroGravityMaterialArmProducesItsOwnSmoothEightNearHorizonFieldsAndTheExactAngularElectricDerivativeFromItsOriginalClosedFaradayTensorR5
import C30RSeatEndsTheActualGaussianMetricHessianAndChargedFaradayGradientOfTheTrueNearHorizonDilationAreTheNativeJetsOfItsOneOriginalLimitingPhysicalTensorPairR2
import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_ELECTROVAC_SCREEN_EQUATIONS_R4
import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_NATIVE_MAXWELL_DILATION_R3
open Set Filter Function Topology
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



/-- Componentwise convergence is proved for the old tensors, not assumed for a second solution. Its positive angular metric and the horizon electric and magnetic fields are read from this same J. -/
theorem the_original_normalized_zero_gravity_material_end_owns_its_actual_Einstein_Maxwell_near_horizon_limit_and_all_of_its_true_metric_Hessians_and_electromagnetic_gradients
 (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)
 (P a δ:ℝ)(pp:0<P)(dp:0<δ)(O:Set (ℝ×ℝ))(oo:IsOpen O)(b:ℝ×ℝ)(bo:b∈O)
 (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X 0 P a δ O)
 (all:ActualNormalizedElectrovacGaussianJetsOnTheSameNativeAngle H X 0 δ O):
 let K:=actualSingleNullCollarRead;let Y:=X∘K
 let W:=K ⁻¹' (Ioo (-δ) δ ×ˢ((univ:Set ℝ)×ˢO))
 let g:=restMassActualNativeSpacetimeTensorPull Y H.g;let F:=restMassActualNativeSpacetimeTensorPull Y H.F
 let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
 let ell:=gncActualNormalizedRadialQuotient (fun z=>f z+2*0)
 let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
 let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
 let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
 let R:=fun (i j:Ix4)(z:SpaceTimeModel)=>F z i j
 let X₂:=gncActualNormalizedRadialQuotient (R 0 2);let X₃:=gncActualNormalizedRadialQuotient (R 0 3)

 let L:=actualNHReferenceRadialScaleCL 0
 ∃A:ActualSmoothNHWrittenData W,
  A.ellV=ell∘ L ∧ A.h₁=h₂∘ L ∧ A.h₂=h₃∘ L ∧ A.a=p∘ L ∧ A.b=q∘ L ∧ A.c=s∘ L ∧
  A.ψ= -(R 0 1∘ L) ∧ A.ζ=R 2 3∘ L ∧
  ∃w>0,∃d>0,Metric.closedBall b d⊆O ∧ w≤δ ∧
   let U:=K ⁻¹' (Ioo (-w) w×ˢ((univ:Set ℝ)×ˢMetric.ball b d))
   (∀x∈U,EinsteinMaxwellAt A.metric A.field x) ∧
   ∀(ε:ℕ→ℝ), (∀n,ε n∈Ioo (0:ℝ) 1)→Tendsto ε atTop (𝓝 0)→∀x∈U,
      (∀i j,ActualNHScalarSecondJetConvergence x
        (fun n y=>actualCoordinatePull (actualNHDilation (ε n)) g y i j) (fun y=>A.metric y i j)) ∧
      (∀i j,ActualNHScalarFirstJetConvergence x
        (fun n y=>actualCoordinatePull (actualNHDilation (ε n)) F y i j) (fun y=>A.field y i j)):=by
 intro K Y W g F f ell h₂ h₃ p q s R X₂ X₃ L
 obtain ⟨A,al,ah₂,ah₃,ap,aq,as',el,mag,electric⟩:=
   the_actual_degenerate_periodic_horizon_has_its_own_smooth_metric_Maxwell_data_and_the_original_closed_field_identifies_both_surviving_angular_electric_rows H X P a δ dp O field all
 obtain ⟨repr,ef,w,wp,d,dd,bd,words⟩:=
   the_genuine_zero_gravity_Einstein_Maxwell_Gaussian_arm_itself_has_its_uniform_linear_limit_for_every_scaled_word_of_all_twelve_actual_metric_and_Faraday_coefficients H X P a δ pp dp O oo b bo field all
 obtain ⟨tube,norm,_,_,_⟩:=field
 obtain ⟨wo,seg,_,_,gs,fs,sym,alt,em,_⟩:=tube
 obtain ⟨ls,hs₂,hs₃,_,_,_⟩:=norm
 let w':=min w δ
 let U:=K ⁻¹' (Ioo (-w') w' ×ˢ((univ:Set ℝ)×ˢMetric.ball b d))
 let U':=K ⁻¹' (Ioo (-w) w×ˢ((univ:Set ℝ)×ˢMetric.ball b d))
 have wu:w'≤w:=min_le_left _ _
 have wd:w'≤δ:=min_le_right _ _
 have incl:U⊆U':=fun _ z=>⟨⟨(neg_le_neg wu).trans_lt z.1.1,z.1.2.trans_le wu⟩,z.2⟩
 have inc:U⊆W:=fun _ z=>⟨⟨(neg_le_neg wd).trans_lt z.1.1,z.1.2.trans_le wd⟩,z.2.1,bd (Metric.ball_subset_closedBall z.2.2)⟩
 have kL(z:SpaceTimeModel):K (L z)=(0,0,(K z).2.2):=by
   ext <;> simp [K,L,actualSingleNullCollarRead,actualNHReferenceRadialScaleCL,axisRead,eAxis]
 have mapL:MapsTo L W W:=by
   intro z hz;change K (L z)∈Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO);rw [kL]
   exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,hz.2.2⟩
 have shift {t:ℝ}(ht:t∈Ioo (0:ℝ) 1)(x:SpaceTimeModel)(xin:x∈W):actualNHDilation t x∈W:=by
   obtain ⟨_,rr,aa,bb⟩:=actualNH_same_native_dilation_axis_reads t x
   have xr:axisRead 1 x∈Ioo (-δ) δ:=xin.1
   have bound:|t*axisRead 1 x|<δ:=by
     rw [abs_mul,abs_of_pos ht.1]
     exact ((mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg (axisRead 1 x))).trans (le_of_eq (one_mul _))).trans_lt (abs_lt.mpr xr)
   have cc:(K (actualNHDilation t x)).2.2=(K x).2.2:=Prod.ext aa bb
   refine ⟨?_,mem_univ _,(show (K (actualNHDilation t x)).2.2∈O by rw [cc];exact xin.2.2)⟩
   change axisRead 1 (actualNHDilation t x)∈Ioo (-δ) δ
   rw [rr];exact abs_lt.mp bound
 have frepr:EqOn (actualDegenerateOriginalWrittenFaraday (R 0 1) X₂ X₃ (R 1 2) (R 1 3) (R 2 3)) F W:=by
   intro z hz
   have sk(i j:Ix4):F z i j= -F z j i:=congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m j i) (alt z)
   have diag(i:Ix4):F z i i=0:=by linarith only [sk i i]
   obtain ⟨ce₂,ce₃⟩:=ef z hz
   have h₂':F z 0 2=axisRead 1 z*X₂ z:=ce₂
   have h₃':F z 0 3=axisRead 1 z*X₃ z:=ce₃
   ext i j
   fin_cases i <;> fin_cases j <;>
     first | rfl | exact (diag _).symm | exact h₂'.symm | exact h₃'.symm
           | exact (sk _ _).symm
           | exact (congrArg Neg.neg h₂'.symm).trans (sk _ _).symm
           | exact (congrArg Neg.neg h₃'.symm).trans (sk _ _).symm
 have gr:actualNHTailMetric (ell∘ L) (h₂∘ L) (h₃∘ L) (p∘ L) (q∘ L) (s∘ L)=A.metric:=by
    unfold ActualSmoothNHWrittenData.metric;rw [al,ah₂,ah₃,ap,aq,as']
 let F₀:=actualDegenerateOriginalWrittenFaraday (R 0 1∘ L) (X₂∘ L) (X₃∘ L) (fun _=>0) (fun _=>0) (R 2 3∘ L)
 have ar:EqOn F₀ A.field W:=by
   intro z hz
   obtain ⟨ex,ey⟩:=electric z hz
   have eψ:A.ψ z= -(R 0 1 (L z)):=congrFun el z
   have e01:R 0 1 (L z)= -A.ψ z:=by linarith only [eψ]
   have m23:R 2 3 (L z)=A.ζ z:=(congrFun mag z).symm
   have E₂:X₂ (L z)= -chartPartial A.ψ z 2:=ex
   have E₃:X₃ (L z)= -chartPartial A.ψ z 3:=ey
   ext i j
   fin_cases i <;> fin_cases j <;>
     simp [F₀,actualDegenerateOriginalWrittenFaraday,ActualSmoothNHWrittenData.field,actualNHTailMaxwellForm,
       Function.comp_apply,E₂,E₃,e01,m23]
 have xs₂:ContDiffOn ℝ ∞ X₂ W:=gnc_actual_normalized_radial_quotient_smooth_in_same_room _ W W wo wo (fs 0 2) seg
 have xs₃:ContDiffOn ℝ ∞ X₃ W:=gnc_actual_normalized_radial_quotient_smooth_in_same_room _ W W wo wo (fs 0 3) seg
 let jets:=fun (ε:ℕ→ℝ)(x:SpaceTimeModel)=>
    (∀i j,ActualNHScalarSecondJetConvergence x (fun n y=>actualCoordinatePull (actualNHDilation (ε n)) g y i j) (fun y=>A.metric y i j)) ∧
    ∀i j,ActualNHScalarFirstJetConvergence x (fun n y=>actualCoordinatePull (actualNHDilation (ε n)) F y i j) (fun y=>A.field y i j)
 have pay(ε:ℕ→ℝ)(ep:∀n,ε n∈Ioo (0:ℝ) 1)(e0:Tendsto ε atTop (𝓝 0))(x:SpaceTimeModel)(xu:x∈U):jets ε x:=by
   let native:=fun ξ:SpaceTimeModel→ℝ=>ActualNHScalarSecondJetConvergence x (fun n=>ξ∘actualNHDilation (ε n)) (ξ ∘ L)
   have jf (ξ:SpaceTimeModel→ℝ)(reg:ContDiffOn ℝ ∞ ξ W)
       (h:ξ=ell ∨ ξ=h₂ ∨ ξ=h₃ ∨ ξ=p ∨ ξ=q ∨ ξ=s ∨ ξ=R 0 1 ∨ ξ=X₂ ∨ ξ=X₃ ∨ ξ=R 1 2 ∨ ξ=R 1 3 ∨ ξ=R 2 3):native ξ:=
     the_actual_uniform_linear_word_bounds_of_an_original_dilated_field_give_its_own_scalar_Hessian_convergence_at_each_genuine_original_point ξ U' W wo x (incl xu) reg (words ξ h) ε ep e0 (fun n=>shift (ep n) x (inc xu)) (mapL (inc xu))
   have gjet:=the_six_own_charged_gaussian_normalized_Hessians_give_the_genuine_native_Hessian_of_every_component_of_the_same_dilated_metric g W wo x ε (fun n=>(ep n).1) (fun n=>shift (ep n) x (inc xu)) ell h₂ h₃ p q s repr (by
     intro ξ h;refine jf ξ ?_ (by tauto);rcases h with h|h|h|h|h|h <;> rw [h] <;> first |exact ls|exact hs₂|exact hs₃|exact gs 2 2|exact gs 2 3|exact gs 3 3)
   have fjet:=the_same_six_original_charged_scalars_pay_all_first_jets_of_the_actual_dilation_of_the_Faraday_form F W wo x ε (fun n=>(ep n).1) e0 (fun n=>shift (ep n) x (inc xu)) (R 0 1) X₂ X₃ (R 1 2) (R 1 3) (R 2 3) frepr (by
     intro ξ h;refine (jf ξ ?_ (by tauto)).first
     rcases h with h|h|h|h|h|h <;> rw [h] <;> first |exact xs₂|exact xs₃|exact fs 0 1|exact fs 1 2|exact fs 1 3|exact fs 2 3)
   refine ⟨?_,?_⟩
   · intro i j;change ActualNHScalarSecondJetConvergence x _ (fun y=>A.metric y i j)
     rw [←gr];exact gjet i j
   · intro i j;apply (fjet i j).congrNativeGerm (fun _=>EventuallyEq.rfl)
     filter_upwards [wo.mem_nhds (inc xu)] with y hy
     exact congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) (ar hy)
 refine ⟨A,al,ah₂,ah₃,ap,aq,as',el,mag,w',lt_min wp dp,d,dd,bd,wd,?_,pay⟩
 intro x xu
 let ε:=fun n:ℕ=>(1/2:ℝ)^n*(1/2)
 have pos:∀n,ε n∈Ioo (0:ℝ) 1:=by
   intro n;change (1/2:ℝ)^n*(1/2)∈Ioo 0 1
   have pn: (1/2:ℝ)^n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
   exact ⟨by positivity, (mul_le_mul_of_nonneg_right pn (by norm_num : (0:ℝ)≤1/2)).trans_lt (by norm_num)⟩
 have lim:Tendsto ε atTop (𝓝 0):=by simpa only [ε,zero_mul] using
   ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num)).mul_const (1/2))
 obtain ⟨jg,jf⟩:=pay ε pos lim x xu
 exact actualNH_same_native_scaled_physical_solution_closes_on_limit W wo g F A.metric A.field gs fs sym (fun y _=>alt y) (fun y h=>(em y h).1) (fun y h=>(em y h).2)
    ε (fun n=>(pos n).1) x (fun n=>shift (pos n) x (inc xu)) (A.metric_lorentz_det x (inc xu)) (fun i j=>(jg i j).first) (fun i j k=>(jg i j).axes k) jf
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_normalized_zero_gravity_material_end_owns_its_actual_Einstein_Maxwell_near_horizon_limit_and_all_of_its_true_metric_Hessians_and_electromagnetic_gradients
