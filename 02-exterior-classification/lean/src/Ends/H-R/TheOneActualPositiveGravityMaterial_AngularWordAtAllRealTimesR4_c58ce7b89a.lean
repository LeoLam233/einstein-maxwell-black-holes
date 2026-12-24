import C30RSeatEndsTheActualNondegenerateGaussianMetricInItsOwnScaledPhysicalTimeRadiusAndAngularCoframeFactorsEveryNormalAndAngularErrorAtExactlyItsNativeOrderR2
import C30RSeatEndsEveryLogRadialAndAngularDerivativeOnTheActualPositiveGravityEndPreservesTheExactOrderOfItsSmoothPeriodicMaterialCoefficientR4
open Set Filter Function Topology
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3 ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
open SpinClifford StationaryRicci ChartCovariance
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



/-- This is the actual positive material radius of the normalized coframe. -/
def positiveMaterialRadius (κ:ℝ)(z:SpaceTimeModel):ℝ:=Real.sqrt (2*axisRead 1 z/κ)

private theorem material_line_radius (κ:ℝ)(kp:0<κ)(z:SpaceTimeModel)(zr:0<axisRead 1 z)(i:Ix4)(s:ℝ):
 positiveMaterialRadius κ (positiveMaterialScaledLine κ i z s)=positiveMaterialRadius κ z*(if i=1 then Real.exp s else 1):=by
 have ax:(axisRead (1:Ix4)) (eAxis 0)=0:=by simp [axisRead,eAxis]
 have ar:(axisRead (1:Ix4)) (eAxis 1)=1:=by simp [axisRead,eAxis]
 by_cases hi:i=1
 · rw [if_pos hi,positiveMaterialScaledLine,if_pos hi]
   unfold positiveMaterialRadius
   simp only [map_add,map_smul,ax,ar,smul_eq_mul,mul_zero,mul_one,add_zero]
   have ee:Real.exp (2*s)=(Real.exp s)^2:=by rw [two_mul,Real.exp_add,pow_two]
   rw [ee,show 2*(axisRead 1 z+axisRead 1 z*((Real.exp s)^2-1))/κ=(2*axisRead 1 z/κ)*(Real.exp s)^2 by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq (Real.exp_pos s).le]
 · have ai:axisRead 1 (eAxis i)=0:=by fin_cases i <;> simp_all [axisRead,eAxis]
   rw [if_neg hi,mul_one,positiveMaterialScaledLine,if_neg hi]
   simp [positiveMaterialRadius,map_add,map_smul,ai]

private theorem genuine_words_on_a_material_radius_factor
 (κ:ℝ)(kp:0<κ)(m:ℕ)(U:Set SpaceTimeModel)(op:IsOpen U)(rad:∀z∈U,0<axisRead 1 z)
 (E f:SpaceTimeModel→ℝ)(fac:∀z∈U,E z=positiveMaterialRadius κ z^m*f z)(I:List Ix4):
 ∀z∈U,positiveMaterialWord κ 0 I E z=positiveMaterialRadius κ z^m*positiveMaterialWord κ (m:ℝ) I f z:=by
 induction I with
 | nil=>exact fac
 | cons i I ih=>
   intro z hz
   have cz:Continuous (positiveMaterialScaledLine κ i z):=by
     by_cases hi:i=1
     · have eq:positiveMaterialScaledLine κ i z=(fun s:ℝ=>z+(s/κ) • eAxis 0+(axisRead 1 z*(Real.exp (2*s)-1)) • eAxis 1):=by funext s;exact if_pos hi
       rw [eq];fun_prop
     · have eq:positiveMaterialScaledLine κ i z=(fun s:ℝ=>z+s • eAxis i):=by funext s;exact if_neg hi
       rw [eq];fun_prop
   have z0:positiveMaterialScaledLine κ i z 0=z:=by by_cases hi:i=1 <;> simp [positiveMaterialScaledLine,hi]
   have near:∀ᶠ s:ℝ in 𝓝 0,positiveMaterialScaledLine κ i z s∈U:=
     cz.continuousAt.tendsto.eventually (op.mem_nhds (z0.symm ▸ hz))
   have eq:(fun s:ℝ=>positiveMaterialWord κ 0 I E (positiveMaterialScaledLine κ i z s))=ᶠ[𝓝 0]
    (fun s:ℝ=>positiveMaterialRadius κ z^m*((if i=1 then Real.exp ((m:ℝ)*s) else 1)*positiveMaterialWord κ (m:ℝ) I f (positiveMaterialScaledLine κ i z s))):=by
       filter_upwards [near] with s hs
       rw [ih _ hs,material_line_radius κ kp z (rad z hz) i s,mul_pow]
       by_cases hi:i=1
       · simp only [if_pos hi,Real.exp_nat_mul];ring
       · simp only [if_neg hi,one_pow,mul_one,one_mul]
   simp only [positiveMaterialWord,zero_mul,Real.exp_zero,ite_self,one_mul]
   rw [eq.deriv_eq,deriv_const_mul_field]

theorem the_true_physical_nondegenerate_normal_mixed_and_angular_metric_errors_on_the_original_material_chart_have_their_sharp_orders_under_all_fixed_scaled_words_at_all_real_times
 (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ T σ δ:ℝ)(kp:0<κ)(tp:0<T)(dp:0<δ)
 (O:Set (ℝ×ℝ))(oo:IsOpen O)(b:ℝ×ℝ)(bo:b∈O)
 (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T σ δ O):
 let K:=actualSingleNullCollarRead
 let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
 let E:=fun (i j:Ix4)(z:SpaceTimeModel)=>
   let L:=positiveGaussianCoframeWriters κ (positiveMaterialRadius κ z)
   let m:=g (gncActualRadialFoot z)
   (L.transpose*g z*L) i j-positiveGaussianCoframeFoot κ (m 2 2) (m 2 3) (m 3 3) i j
 ∃w:ℝ,0<w ∧ ∃d:ℝ,0<d ∧ Metric.closedBall b d⊆O ∧
 ∀(i j:Ix4)(I:List Ix4),∃B:ℝ,0≤B ∧
 ∀z:SpaceTimeModel,axisRead 1 z∈Ioo (0:ℝ) w→(K z).2.2∈Metric.ball b d→
 |positiveMaterialWord κ 0 I (E i j) z|≤B*positiveMaterialRadius κ z^(positiveGaussianCoframeOrder i j):=by
 intro K g E
 let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
 have wo:IsOpen W:=(isOpen_Ioo.prod (isOpen_univ.prod oo)).preimage K.continuous
 let U:=W∩{z:SpaceTimeModel|0<axisRead 1 z}
 have uo:IsOpen U:=wo.inter (isOpen_lt continuous_const (axisRead 1).continuous)
 obtain ⟨C,sm,period,reconstruction⟩:=the_genuine_positive_gravity_original_material_metric_has_all_its_scaled_coframe_errors_factored_by_their_own_radius_to_the_first_or_second_power_with_a_smooth_periodic_quotient H X κ T σ δ kp O field
 let bound:ℝ→ℝ→ℝ→Prop:=fun m w d=>∀f:SpaceTimeModel→ℝ,ContDiffOn ℝ ∞ f W→(∀z∈W,f (z+T • eAxis 0)=f z)→∀I:List Ix4,∃B≥0,∀z:SpaceTimeModel,axisRead 1 z∈Ioo (0:ℝ) w→(K z).2.2∈Metric.ball b d→|positiveMaterialWord κ m I f z|≤B
 have all(m:ℝ):∃w>0,∃d>0,Metric.closedBall b d⊆O ∧ bound m w d:=
   all_true_log_radial_time_and_angular_derivatives_preserve_any_fixed_power_of_the_material_radius_on_the_original_positive_gravity_collar κ m δ T dp tp O oo b bo
 obtain ⟨w₁,h₁,d₁,g₁,e₁,a₁⟩:=all 1
 obtain ⟨w₂,h₂,d₂,g₂,_,a₂⟩:=all 2
 let w:=min δ (min w₁ w₂);let d:=min d₁ d₂
 have e:Metric.closedBall b d⊆O:=(Metric.closedBall_subset_closedBall (min_le_left _ _)).trans e₁
 refine ⟨w,lt_min dp (lt_min h₁ h₂),d,lt_min g₁ g₂,e,?_⟩
 intro i j I
 let m:=positiveGaussianCoframeOrder i j
 have small:bound (m:ℝ) w d:=by
   have choice:m=1 ∨ m=2:=by change (if _ then 1 else 2)=1 ∨ (if _ then 1 else 2)=2;split <;> simp_all
   rcases choice with one|two
   · rw [one,Nat.cast_one];intro f sm per I
     obtain ⟨B,hB,est⟩:=a₁ f sm per I
     exact ⟨B,hB,fun z hz ha=>est z ⟨hz.1,hz.2.trans_le ((min_le_right ..).trans (min_le_left _ _))⟩ (Metric.ball_subset_ball (min_le_left _ _) ha)⟩
   · rw [two,Nat.cast_ofNat];intro f sm per I
     obtain ⟨B,hB,est⟩:=a₂ f sm per I
     exact ⟨B,hB,fun z hz ha=>est z ⟨hz.1,hz.2.trans_le ((min_le_right ..).trans (min_le_right _ _))⟩ (Metric.ball_subset_ball (min_le_right _ _) ha)⟩
 have fac(z)(zu:z∈U):E i j z=positiveMaterialRadius κ z^m*C z i j:=by
   have pp:0<2*axisRead 1 z/κ:=div_pos (mul_pos (by norm_num) zu.2) kp
   have sq:=Real.sq_sqrt pp.le
   have eq:axisRead 1 z=κ*(positiveMaterialRadius κ z)^2/2:=by unfold positiveMaterialRadius;rw [sq];field_simp [kp.ne']
   exact reconstruction z zu.1 (positiveMaterialRadius κ z) (Real.sqrt_pos.mpr pp) eq i j
 obtain ⟨B,Bp,price⟩:=small (fun z=>C z i j) (sm i j) (fun z hz=>congrArg (fun D:Matrix Ix4 Ix4 ℝ=>D i j) (period z hz)) I
 refine ⟨B,Bp,?_⟩
 intro z hz ha
 have zu:z∈U:=⟨⟨⟨(neg_lt_zero.mpr dp).trans hz.1,hz.2.trans_le (min_le_left _ _)⟩,mem_univ _,e (Metric.ball_subset_closedBall ha)⟩,hz.1⟩
 have nn:0≤positiveMaterialRadius κ z^m:=pow_nonneg (Real.sqrt_nonneg _) _
 rw [genuine_words_on_a_material_radius_factor κ kp m U uo (fun _ h=>h.2) (E i j) (fun z=>C z i j) fac I z zu,abs_mul,abs_of_nonneg nn,mul_comm B]
 exact mul_le_mul_of_nonneg_left (price z hz ha) nn
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_physical_nondegenerate_normal_mixed_and_angular_metric_errors_on_the_original_material_chart_have_their_sharp_orders_under_all_fixed_scaled_words_at_all_real_times
