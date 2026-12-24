import TOD4_SCHAUDER_NEWTON_ACTUAL_HESSIAN_SUBTRACT_DCT_R3

/-! Identification of the ordinary same-source Newton Hessian
with its compensated singular-integral representation. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_regular_unit_mass_limit :
    Tendsto (fun n : ℕ=>graphNewtonRegularBallMass (((n:ℝ)+1)⁻¹) 1) atTop (𝓝 1) := by
  have H : ContinuousAt (fun t : ℝ=>(1+t)^(-(3/2):ℝ)) 0 :=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
  have h := H.tendsto.comp actualNewton_regularization_parameter
  simpa only [graphNewtonRegularBallMass,one_pow,one_mul,add_zero,Real.one_rpow,Function.comp_def] using h

theorem actualNewton_regular_Hessian_recombine
    (u : SpaceModel→ℝ) (hu : Continuous u) (hK : HasCompactSupport u)
    (x : SpaceModel) (i j : Ix3) (t : ℝ) (ht : 0<t) :
    (∫ y,graphNewtonRegularHessian t y i j*u (x-y))=
      (∫ y,graphNewtonRegularHessian t y i j*graphNewtonSubtractedSource u x y)+
        (if i=j then (1/3:ℝ) else 0)*graphNewtonRegularBallMass t 1*u x := by
  let φ := u ∘ graphNewtonReflectAt x
  let K := fun y=>graphNewtonRegularHessian t y i j
  let A := graphNewtonAnnulus 0 1
  let S := A.indicator (fun y=>K y*u x)
  have cK : Continuous K := actualNewton_regular_hessian_continuous t ht i j
  have cφ : Continuous φ := hu.comp (graphNewtonReflectAt_isometry x).continuous
  have kφ : HasCompactSupport φ := hK.comp_isClosedEmbedding (graphNewtonReflectAt_isometry x).isClosedEmbedding
  have I : Integrable (fun y=>K y*φ y) :=
    (cK.mul cφ).integrable_of_hasCompactSupport kφ.mul_left
  have cS : IsCompact A := graphNewtonAnnulus_compact 0 1
  have J : Integrable S := (integrable_indicator_iff cS.measurableSet).mpr
    ((cK.mul continuous_const).continuousOn.integrableOn_compact cS)
  have hE : (fun y=>K y*graphNewtonSubtractedSource u x y)=
      (fun y=>K y*φ y)-S := by
    funext y
    by_cases hy : y∈A
    · change K y*(u (x-y)-A.indicator (fun _=>u x) y)=K y*u (x-y)-A.indicator (fun z=>K z*u x) y
      rw [indicator_of_mem hy,indicator_of_mem hy,mul_sub]
    · change K y*(u (x-y)-A.indicator (fun _=>u x) y)=K y*u (x-y)-A.indicator (fun z=>K z*u x) y
      rw [indicator_of_notMem hy,indicator_of_notMem hy,sub_zero,sub_zero]
  have hS : (∫ y,S y)=(if i=j then (1/3:ℝ) else 0)*graphNewtonRegularBallMass t 1*u x := by
    unfold S
    rw [integral_indicator cS.measurableSet,integral_mul_const]
    rw [actualNewton_regular_hessian_ball_slot_mass _ _ ht zero_lt_one]
  change (∫ y,K y*φ y)=(∫ y,K y*graphNewtonSubtractedSource u x y)+_
  rw [hE]
  change (∫ y,K y*φ y)=(∫ y,K y*φ y-S y)+_
  rw [integral_sub I J,hS]
  ring

theorem actualNewton_convolution_Hessian_same_source
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hK : HasCompactSupport u)
    (x : SpaceModel) (i j : Ix3) :
    graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (graphNewtonConvolution u)) x=
      (∫ y,graphNewtonHessian y i j*graphNewtonSubtractedSource u x y)+
        (if i=j then (1/3:ℝ) else 0)*u x := by
  have hOld := actualNewton_convolution_hessian_same_regular_limit u hu hK x i j
  have hSub := actualNewton_convolution_subtracted_Hessian_limit u hu hK x i j
  let a := if i=j then (1/3:ℝ) else 0
  have hMass := (tendsto_const_nhds (x:=a)).mul actualNewton_regular_unit_mass_limit |>.mul
    (tendsto_const_nhds (x:=u x))
  have hNew := hSub.add hMass
  have hRead (n : ℕ) :
      (∫ y,graphNewtonRegularHessian (((n:ℝ)+1)⁻¹) y i j*u (x-y))=
        (∫ y,graphNewtonRegularHessian (((n:ℝ)+1)⁻¹) y i j*graphNewtonSubtractedSource u x y)+
        a*graphNewtonRegularBallMass (((n:ℝ)+1)⁻¹) 1*u x :=
    actualNewton_regular_Hessian_recombine u hu.continuous hK x i j _ (by positivity)
  simp_rw [hRead] at hOld
  simpa only [mul_one,a] using tendsto_nhds_unique hOld hNew

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_regular_unit_mass_limit
#print axioms EMClassification.Tod4.actualNewton_regular_Hessian_recombine
#print axioms EMClassification.Tod4.actualNewton_convolution_Hessian_same_source