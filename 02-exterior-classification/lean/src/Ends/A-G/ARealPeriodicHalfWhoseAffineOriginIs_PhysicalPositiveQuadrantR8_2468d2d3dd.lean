import TOD2_CORNER_GNC_ACTUAL_COMPLETED_METRIC_AFFINE_B_RAYS_R3
import C30RSeatEndsTheRealMixedEinsteinMaxwellConstraintsOfEachMissingOriginArmForceItsOwnNormalCurlToVanishAndGiveAllPeriodicRadialJetsOnTheSameSignedGaussianSourceR4
import C30RSeatEndsTheRealPositiveQuadrantMapsIntoTheSameFourDimensionalSpacetimeAsAnImmersionWithItsOwnExactPhysicalPositiveKillingPeriodR3
import C30RSeatEndsTheSamePhysicalMetricAndFaradayBilinearsHaveTheirRegularSixComponentReadingsInTheActualTwoAxisVelocityAndNoSpuriousNullPoleR3
import C30RSeatEndsTheActualCompletedFaradayGeneratorComponentHasASmoothFactorOfItsOwnFirstNullAxisDirectlyInTheTwoSidedCornerRoomR5
import TOD2_CORNER_GNC_ACTUAL_SHEET_RADIAL_JETS_CONSTANT_IN_TIME_R2
open Set Filter Function Topology TopologicalSpace Metric MeasureTheory
open scoped Topology ContDiff Manifold Interval BigOperators Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Besides giving point values and C∞ matrix entries, retain precisely
the same physical coefficient witnesses used to construct this metric.
This lets the canonical simultaneous normal exponential use its TWO
genuine straight axes without postulating a new completed metric. -/
def ActualRegisteredNormalFormOfTheCompletedArm (κ P:ℝ)(G:Cov2)(O:Set SpaceTimeModel):Prop :=
  ∃(f:SpaceTimeModel→ℝ)(h:Fin 2→SpaceTimeModel→ℝ)(s:Fin 2→Fin 2→SpaceTimeModel→ℝ),
    G=gncActualCompletedMetricMatrix κ P f h s ∧
    ContDiffOn ℝ ∞ (gncActualCompletedCornerCoefficient κ P f) O ∧
    (∀k,ContDiffOn ℝ ∞ (gncActualCompletedCornerCoefficient κ P (h k)) O) ∧
    ∀z i j, G z i j=G z j i

theorem ActualRegisteredNormalFormOfTheCompletedArm.mono
    {κ P:ℝ}{G:Cov2}{O V:Set SpaceTimeModel}
    (h:ActualRegisteredNormalFormOfTheCompletedArm κ P G O)(inc:V⊆O):
    ActualRegisteredNormalFormOfTheCompletedArm κ P G V := by
  obtain ⟨f,v,s,eq,hf,hv,sym⟩:=h
  exact ⟨f,v,s,eq,hf.mono inc,fun k=>(hv k).mono inc,sym⟩

/-- The regular extension on each omitted-origin side is an actual pair
(g,F). On every positive source point it equals the physical pullback
through exactly the old J at (v,r,y)=(log(A)/κ,κAB/2,y). The domain
on the other side of A=0 is only a smooth extension, not extra points
asserted to exist in M. -/
theorem the_genuine_signed_arm_produces_its_two_axis_completion_with_the_entire_actual_positive_domain_read_when_the_source_has_its_original_inward_side
    (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ P a δ:ℝ)(O:Set (ℝ×ℝ))
    (kp:0<κ)(pp:0<P)(dp:0<δ)(oo:IsOpen O)(b:ℝ×ℝ)(bo:b∈O)
    (arm:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ P a δ O):
    let K:=actualSingleNullCollarRead;let Y:=X∘K;let L:=Y∘gncActualLogQuadrant κ
    let z₀:=b.1 • eAxis 2+b.2 • eAxis 3
    ∃U:Opens SpaceTimeModel,z₀∈U ∧ ∃G F:Cov2,
      (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U ∧ ContDiffOn ℝ ∞ (fun z=>F z i j) U) ∧
      (∀z∈U,(G z).det<0) ∧
      (∀z∈U,0<z 0→0<z 1→G z=restMassActualNativeSpacetimeTensorPull L H.g z ∧
        F z=restMassActualNativeSpacetimeTensorPull L H.F z ∧ ((∀r∈Ioo (0:ℝ) δ,∀b∈O,∀t:ℝ,X (r,t,b)∈H.outside)→L z∈H.outside)) ∧
      (∀z∈U,G z 0 1=1/2 ∧ G z 1 1=0 ∧ G z 1 2=0 ∧ G z 1 3=0) ∧
      ActualRegisteredNormalFormOfTheCompletedArm κ P G U ∧
      (∀z∈U,z 0=0∨z 1=0→let x:=gncActualMeanSmoothQuadrantCore κ z
        G z 2 2=restMassActualNativeSpacetimeTensorPull Y H.g x 2 2 ∧
        G z 2 3=restMassActualNativeSpacetimeTensorPull Y H.g x 2 3 ∧
        G z 3 3=restMassActualNativeSpacetimeTensorPull Y H.g x 3 3):=by
  intro K Y L z₀
  let g:=restMassActualNativeSpacetimeTensorPull Y H.g;let F:=restMassActualNativeSpacetimeTensorPull Y H.F
  let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
  let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0);let f₁:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
  let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2);let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
  let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
  let Z:=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F
  obtain ⟨_,jets⟩:=every_original_periodic_missing_arm_pays_its_own_normal_curl_and_every_joint_radial_order_on_its_actual_signed_source H X κ P a δ O arm
  obtain ⟨tube,norm,_,edge,_⟩:=arm
  obtain ⟨wo,_,time,reg,gs,fs,_,anti,_,period⟩:=tube
  obtain ⟨_,_,_,repr,pos,shift⟩:=norm
  obtain ⟨U,uz,room,core,stable,complete⟩:=the_same_native_v_r_and_physical_label_box_produces_one_period_compact_angular_subblock_and_one_whole_corner_room_for_every_time_flat_coefficient δ P κ dp pp kp O oo b bo
  let C:=gncActualCompletedCornerCoefficient κ P
  let R:=fun (i j:Ix4)(z:SpaceTimeModel)=>F z i j
  let D₂:=physicalCornerAFactor (C (R 0 2));let D₃:=physicalCornerAFactor (C (R 0 3))
  let gm:Cov2:=fun z=>physicalABMetric (axisRead 1 z) (C f₁ z) (C h₂ z) (C h₃ z) (C p z) (C q z) (C s z)
  let fm:Cov2:=fun z=>physicalABFaraday κ (axisRead 0 z) (axisRead 1 z) (C (R 0 1) z) (C (R 1 2) z) (C (R 1 3) z) (D₂ z) (D₃ z) (C (R 2 3) z)
  have weak {u:SpaceTimeModel→ℝ} {n:ℕ} (h:gncActualTimeFlatOrder W (n+1) u):gncActualTimeFlatOrder W n u:=gnc_actual_time_flat_weakens u W n (n+1) (Nat.le_succ _) h
  have realpart(i j:Ix4)(n:ℕ)(jet:gncActualComplexTimeFlatOrder W n (fun z=>Z z i j)):
      gncActualTimeFlatOrder W n (R i j):=by
    simpa only [Z,R,gncOriginalWrittenGNCComplexPair,complexPhysicalPair,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using jet.1
  have mj(i j:Ix4):∀z∈W,g (z+P • eAxis 0) i j=g z i j:=fun z hz=>congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) (period z hz).1
  have ej(i j:Ix4):∀z∈W,R i j (z+P • eAxis 0)=R i j z:=fun z hz=>congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) (period z hz).2
  have Ff:=complete f₁ (fun n=>(jets n).f) (fun z hz=>(shift z hz).1)
  have Fh:=complete h₂ (fun n=>weak (jets n).h₂F) (fun z hz=>(shift z hz).2.1)
  have Fk:=complete h₃ (fun n=>weak (jets n).h₃F) (fun z hz=>(shift z hz).2.2)
  have Fp:=complete p (fun n=>weak (jets n).pF) (mj 2 2)
  have Fq:=complete q (fun n=>weak (jets n).qF) (mj 2 3)
  have Fs:=complete s (fun n=>weak (jets n).sF) (mj 3 3)
  have Fe:=complete (R 0 1) (fun n=>weak (realpart 0 1 _ (jets n).E)) (ej 0 1)
  have Fa:=complete (R 0 2) (fun n=>weak (realpart 0 2 _ ((jets n).X 0))) (ej 0 2)
  have Fb:=complete (R 0 3) (fun n=>weak (realpart 0 3 _ ((jets n).X 1))) (ej 0 3)
  have FJ:=complete (R 1 2) (fun n=>realpart 1 2 _ ((jets n).J 0)) (ej 1 2)
  have Fj:=complete (R 1 3) (fun n=>realpart 1 3 _ ((jets n).J 1)) (ej 1 3)
  have Fm:=complete (R 2 3) (fun n=>weak (realpart 2 3 _ ((jets n).B 0 1))) (ej 2 3)
  have zero(z)(hz:z∈W)(zr:axisRead 1 z=0)(k:Fin 2):F z 0 (gncOriginalScreenAxis k)=0:=by
    have h:=congrArg Complex.re ((edge z hz zr).1 k)
    simpa only [gncOriginalWrittenGNCComplexPair,complexPhysicalPair,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,Complex.zero_re] using h
  obtain ⟨DA,fact₂⟩:=the_completed_physical_Faraday_null_row_vanishes_on_its_first_axis_and_has_its_own_smooth_regular_division W time κ P U core stable (R 0 2) (fun z hz zr=>zero z hz zr 0) Fa
  obtain ⟨DB,fact₃⟩:=the_completed_physical_Faraday_null_row_vanishes_on_its_first_axis_and_has_its_own_smooth_regular_division W time κ P U core stable (R 0 3) (fun z hz zr=>zero z hz zr 1) Fb
  have sm(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>gm z i j) U ∧ ContDiffOn ℝ ∞ (fun z=>fm z i j) U:=by
    have ac:ContDiffOn ℝ ∞ (axisRead 0) U:=(axisRead 0).contDiff.contDiffOn
    have bc:ContDiffOn ℝ ∞ (axisRead 1) U:=(axisRead 1).contDiff.contDiffOn
    fin_cases i <;> fin_cases j <;> constructor <;>
      simp [gm,fm,physicalABMetric,physicalABFaraday,physicalSixFaraday,Matrix.of_apply,C,D₂,D₃] <;> fun_prop (disch:=assumption)
  have axread(z)(hz:z∈U)(axis:z 0=0∨z 1=0)(u:SpaceTimeModel→ℝ)(flat:∀n,gncActualTimeFlatOrder W n u):C u z=u (gncActualMeanSmoothQuadrantCore κ z):=by
    let y:=gncActualMeanSmoothQuadrantCore κ z
    have yr:axisRead 1 y=0:=by rcases axis with h|h <;> simp [y,gncActualMeanSmoothQuadrantCore,axisRead,eAxis,h]
    have ct(t:ℝ):u (y+(P*t) • eAxis 0)=u y:=
      gnc_actual_all_flat_orders_make_every_same_sheet_radial_word_constant W wo u time flat y (core hz) yr (P*t) 0
    have notpos:¬(0<z 0 ∧ 0<z 1):=by
      rintro ⟨a,b⟩;rcases axis with x|x <;> linarith
    change gncActualCompletedCornerCoefficient κ P u z=_
    unfold gncActualCompletedCornerCoefficient gncActualZeroOutsideOpenQuadrant
    rw [if_neg notpos,add_zero];change (∫t in (0:ℝ)..1,u (y+(P*t) • eAxis 0))=u y
    simp only [ct,intervalIntegral.integral_const];simp
  have screen(z)(hz:z∈U)(axis:z 0=0∨z 1=0):
      C p z=p (gncActualMeanSmoothQuadrantCore κ z) ∧ C q z=q (gncActualMeanSmoothQuadrantCore κ z) ∧ C s z=s (gncActualMeanSmoothQuadrantCore κ z):=
    ⟨axread z hz axis p (fun n=>weak (jets n).pF),axread z hz axis q (fun n=>weak (jets n).qF),axread z hz axis s (fun n=>weak (jets n).sF)⟩
  have zA:z₀ 0=0:=by simp [z₀,eAxis]
  have at₀:=screen z₀ uz (Or.inl zA)
  have sdet:0<gncScreenDet (C p z₀) (C q z₀) (C s z₀):=by rw [at₀.1,at₀.2.1,at₀.2.2];exact (pos _ (core uz)).2
  have sc:ContinuousAt (fun z=>gncScreenDet (C p z) (C q z) (C s z)) z₀:=
    ((((Fp _ uz).contDiffAt (U.isOpen.mem_nhds uz)).continuousAt.mul ((Fs _ uz).contDiffAt (U.isOpen.mem_nhds uz)).continuousAt).sub (((Fq _ uz).contDiffAt (U.isOpen.mem_nhds uz)).continuousAt.pow 2))
  have nh:{z|0<gncScreenDet (C p z) (C q z) (C s z)}∈𝓝 z₀:=sc.preimage_mem_nhds (Ioi_mem_nhds sdet)
  obtain ⟨V,vs,vo,vz⟩:=_root_.mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds uz) nh)
  refine ⟨⟨V,vo⟩,vz,gm,fm,fun i j=>⟨(sm i j).1.mono (fun x hx=>(vs hx).1),(sm i j).2.mono (fun x hx=>(vs hx).1)⟩,?_,?_,fun _ _=>⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · intro z hz
    change (physicalABMetric _ _ _ _ _ _ _).det<0
    rw [the_determinant_of_the_actual_completed_metric_is_the_same_screen_determinant_with_its_true_null_normalization]
    have pr:0<gncScreenDet (C p z) (C q z) (C s z):=(vs hz).2
    linarith
  · intro z vz za zb
    have hz:z∈U:=(vs vz).1;let x:=gncActualLogQuadrant κ z
    have hx:x∈W:=room z hz za zb
    have rx:axisRead 1 x=κ*axisRead 0 z*axisRead 1 z/2:=gnc_actual_log_quadrant_true_radial_slot κ z
    have actual(u:SpaceTimeModel→ℝ):C u z=u x:=gnc_actual_completed_real_coefficient_is_literal_in_positive_quadrant κ P u z za zb
    have graw:g x=gncMetricMat ((κ*axisRead 0 z*axisRead 1 z/2)*(-2*κ+(κ*axisRead 0 z*axisRead 1 z/2)*f₁ x))
        ((κ*axisRead 0 z*axisRead 1 z/2)*h₂ x) ((κ*axisRead 0 z*axisRead 1 z/2)*h₃ x) (p x) (q x) (s x):=by
      calc
        g x=gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f₁ z) h₂ h₃ p q s x := (repr hx).symm
        _=_:=by
          change gncMetricMat ((axisRead 1 x)*(-2*κ+(axisRead 1 x)*f₁ x)) ((axisRead 1 x)*h₂ x) ((axisRead 1 x)*h₃ x) (p x) (q x) (s x)=_
          rw [rx]
    have two:F x 0 2=(axisRead 0 z)*D₂ z:=(actual (R 0 2)).symm.trans (fact₂ z hz)
    have three:F x 0 3=(axisRead 0 z)*D₃ z:=(actual (R 0 3)).symm.trans (fact₃ z hz)
    have fr:=the_original_skew_Faraday_matrix_is_exactly_its_own_six_slots (F x) (fun i j=>congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i j) (anti x))
    rw [two,three] at fr
    have read(i j:Ix4):gm z i j=restMassActualNativeSpacetimeTensorPull L H.g z i j ∧ fm z i j=restMassActualNativeSpacetimeTensorPull L H.F z i j:=by
      have rwg:=the_two_tensor_read_through_the_actual_positive_exponential_logchart_is_the_native_Gaussian_tensor_on_its_literal_velocity_columns Y H.g κ kp.ne' z za (reg x hx).1.1 i j
      have rwf:=the_two_tensor_read_through_the_actual_positive_exponential_logchart_is_the_native_Gaussian_tensor_on_its_literal_velocity_columns Y H.F κ kp.ne' z za (reg x hx).1.1 i j
      obtain ⟨ag,af⟩:=the_actual_corner_metric_and_Faraday_slots_are_the_two_original_bilinears_in_the_derivative_of_the_log_chart κ kp.ne' z za g F x (f₁ x) (h₂ x) (h₃ x) (p x) (q x) (s x) (F x 0 1) (F x 1 2) (F x 1 3) (D₂ z) (D₃ z) (F x 2 3) i j graw fr
      constructor
      · change physicalABMetric _ _ _ _ _ _ _ i j=_
        simp only [actual];exact ag.symm.trans rwg.symm
      · change physicalABFaraday _ _ _ _ _ _ _ _ _ i j=_
        simp only [actual];exact af.symm.trans rwf.symm
    exact ⟨Matrix.ext fun i j=>(read i j).1, Matrix.ext fun i j=>(read i j).2,
      fun interiorSide=>the_positive_quadrant_read_by_the_same_signed_original_exponential_stays_inside_the_original_domain_of_outer_communications H X κ δ O kp interiorSide z za zb hx⟩
  · let hs : Fin 2→SpaceTimeModel→ℝ := ![h₂,h₃]
    let ss : Fin 2→Fin 2→SpaceTimeModel→ℝ := ![![p,q],![q,s] ]
    refine ⟨f₁,hs,ss,?_,Ff.mono (fun z hz=>(vs hz).1),?_,?_⟩
    · funext z;ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gm,hs,ss,C,physicalABMetric,gncActualCompletedMetricMatrix,gncActualCompletedMetricValue,
          gncActualCornerReadVelocity,gncQuadrantMetricValue,axisRead,eAxis,Fin.sum_univ_two,Matrix.of_apply] <;> ring
    · intro k
      fin_cases k
      · exact Fh.mono (fun z hz=>(vs hz).1)
      · exact Fk.mono (fun z hz=>(vs hz).1)
    · intro z i j
      fin_cases i <;> fin_cases j <;> rfl
  · intro z vz az;exact screen z (vs vz).1 az

theorem the_same_missing_origin_periodic_exponential_half_has_a_regular_material_quadrant_and_a_smooth_nondegenerate_true_metric_and_Faraday_completion_at_the_same_material_angle
    (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ P a δ:ℝ)(O:Set (ℝ×ℝ))
    (kp:0<κ)(pp:0<P)(dp:0<δ)(oo:IsOpen O)(b:ℝ×ℝ)(bo:b∈O)
    (arm:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ P a δ O):
    let K:=actualSingleNullCollarRead;let Y:=X∘K;let L:=Y∘gncActualLogQuadrant κ
    let z₀:=b.1 • eAxis 2+b.2 • eAxis 3
    ∃U:Opens SpaceTimeModel,z₀∈U ∧ ∃G F:Cov2,
      (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U ∧ ContDiffOn ℝ ∞ (fun z=>F z i j) U) ∧
      (∀z∈U,(G z).det<0) ∧
      (∀z∈U,0<z 0→0<z 1→G z=restMassActualNativeSpacetimeTensorPull L H.g z ∧
        F z=restMassActualNativeSpacetimeTensorPull L H.F z) ∧
      (∀z∈U,G z 0 1=1/2 ∧ G z 1 1=0 ∧ G z 1 2=0 ∧ G z 1 3=0) ∧
      ActualRegisteredNormalFormOfTheCompletedArm κ P G U ∧
      (∀z∈U,z 0=0∨z 1=0→let x:=gncActualMeanSmoothQuadrantCore κ z
        G z 2 2=restMassActualNativeSpacetimeTensorPull Y H.g x 2 2 ∧
        G z 2 3=restMassActualNativeSpacetimeTensorPull Y H.g x 2 3 ∧
        G z 3 3=restMassActualNativeSpacetimeTensorPull Y H.g x 3 3):=by
  intro K Y L z₀
  obtain ⟨U,uz,G,F,smooth,det,interior,rows,normal,axes⟩:=the_genuine_signed_arm_produces_its_two_axis_completion_with_the_entire_actual_positive_domain_read_when_the_source_has_its_original_inward_side H X κ P a δ O kp pp dp oo b bo arm
  exact ⟨U,uz,G,F,smooth,det,fun z hz za zb=>⟨(interior z hz za zb).1,(interior z hz za zb).2.1⟩,rows,normal,axes⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_missing_origin_periodic_exponential_half_has_a_regular_material_quadrant_and_a_smooth_nondegenerate_true_metric_and_Faraday_completion_at_the_same_material_angle
#print axioms EMClassification.C30RSeatEnds.the_genuine_signed_arm_produces_its_two_axis_completion_with_the_entire_actual_positive_domain_read_when_the_source_has_its_original_inward_side
