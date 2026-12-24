import integration_tod3.SpinActualTheTrueDimensionalPolarRaysAreControlledByTheOriginalPhysicalVolumeWithAnArbitraryPositiveCylindricalScale
import integration_tod3.SpinActualOneSidedRaysExactElectric
import integration_tod3.SpinActualMarkedPolarRayProduction
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Metric Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators ENNReal NNReal Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {M I : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] [ChartedSpace SpaceModel M] [Fintype I]

theorem actual_spin_the_real_original_growing_rays_have_their_exact_physical_electric_read_and_true_volume_constant_at_every_positive_mass_scale
    {A : ActualSpatialMetricAtlas M} (D : ActualSpinEndHeightCover M I)
    (W : Set M) (E : M→SpaceModel→Tangent) (p : M) (s₀ : ℝ)
    (EC : ∀ i,ContinuousOn (fun y=>E p y i) (A.halfWrittenTarget W p))
    (tail : ∀ y : SpaceModel,Real.exp s₀≤‖y‖→y∈A.halfWrittenTarget W p)
    (κ:ℝ) (κ0:0≤κ)
    (density : ∀ y : SpaceModel,Real.exp s₀≤‖y‖→
      1≤κ*(‖y‖^3*actualHorizontalChartDensity (A.metric p) y))
    (height : ∀ a t,s₀≤t→D.height (actualMarkedPolarRayMap A p (a,t))=t)
    (sy : ∀ y∈(A.chart p).target,∀ i j,A.metric p y i j=A.metric p y j i)
    (po : ∀ y∈(A.chart p).target,∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (K : ℝ) (K₀ : 0≤K) (s₀p : 0≤s₀)
    (far : 2*K*Real.exp (-s₀/2)≤1/2)
    (price : ∀ y : SpaceModel,Real.exp s₀≤‖y‖→
      |actualNativeElectricCoefficient (A.metric p) (E p) y y/2-1|
        ≤K*((1+Real.log ‖y‖)/‖y‖)) :
    ∃ C : ActualMarkedOneSidedRays (A:=A) D W E GraphUnitSphere actualSpinAngularMeasure,
      C.s₀=s₀ ∧ C.map=actualMarkedPolarRayMap A p ∧
      (∀ a t,s₀≤t→let y := actualSpinPolarLog (a,t);
        actualNativeElectricCoefficient (A.metric p) (E p) y y=2*C.electric a t) ∧
      ∀ a,IntegrableOn (fun t=>C.electric a t-1) (Ici C.s₀) ∧
        (∫ t in Ici C.s₀,|C.electric a t-1|)≤4*K*Real.exp (-s₀/2) := by
  classical
  let e := A.chart p
  let n := E p
  let z := fun (a : GraphUnitSphere) t=>actualSpinPolarLog (a,t)
  let s := fun t : ℝ=>max s₀ t
  let u := fun (a : GraphUnitSphere) t=>Real.exp (s t) • a.val
  let q := fun (a : GraphUnitSphere) t=>actualNativeElectricCoefficient (A.metric p) n (z a (s t)) (u a t)/2
  have yt (a : GraphUnitSphere) (t : ℝ) : z a (s t)∈A.halfWrittenTarget W p := by
    apply tail
    rw [actual_spinPolarLog_radius]
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  have hq (a : GraphUnitSphere) (t : ℝ) (ht : s₀≤t) :
      actualNativeElectricCoefficient (A.metric p) n (z a t) (Real.exp t • a.val)=2*q a t := by
    have st : s t=t := max_eq_right ht
    unfold q u
    rw [st]
    ring
  have PE (a : GraphUnitSphere) (t : ℝ) (ht : s₀≤t) :
      |q a t-1|≤K*((1+Real.log (Real.exp t))/Real.exp t) := by
    have h : Real.exp s₀≤‖z a t‖ := by
      rw [actual_spinPolarLog_radius]
      exact Real.exp_le_exp.mpr ht
    have W := price (z a t) h
    rw [actual_spinPolarLog_radius] at W
    have J : q a t=actualNativeElectricCoefficient (A.metric p) n (z a t) (z a t)/2 := by
      unfold q u
      rw [show s t=t from max_eq_right ht]
      rfl
    rw [J]
    exact W
  have late (a : GraphUnitSphere) (t : ℝ) (ht : s₀≤t) : 1/2≤q a t := by
    have p0 := PE a t ht
    rw [Real.log_exp] at p0
    have LE : 1+t≤2*Real.exp (t/2) := by
      linarith only [Real.add_one_le_exp (t/2)]
    have calcBound : K*((1+t)/Real.exp t)≤2*K*Real.exp (-t/2) := by
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right LE (Real.exp_pos t).le) K₀).trans_eq ?_
      rw [mul_div_assoc,←Real.exp_sub]
      rw [show t/2-t= -t/2 by ring]
      ring
    have monot : 2*K*Real.exp (-t/2)≤2*K*Real.exp (-s₀/2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht])) (by positivity)
    have q0 := p0.trans (calcBound.trans (monot.trans far))
    have lower := neg_le_abs (q a t-1)
    linarith only [lower,q0]
  have qC (a : GraphUnitSphere) : Continuous (q a) := by
    have sC : Continuous s := continuous_const.max continuous_id
    have uC : Continuous (u a) := (Real.continuous_exp.comp sC).smul continuous_const
    have C := (actual_native_spin_frames_smooth e.target (A.metric p) (A.metricSmooth p) sy po).1
    have En (i : Ix3) : Continuous (fun t=>n (z a (s t)) i) :=
      continuousOn_univ.mp ((EC i).comp
        uC.continuousOn (fun x _=>yt a x))
    have hc (i j : Ix3) : Continuous (fun t=>actualSpinCoframe (A.metric p (z a (s t))) i j) :=
      continuousOn_univ.mp ((C i j).continuousOn.comp uC.continuousOn (fun x _=>(yt a x).1))
    have hv (j : Ix3) : Continuous (fun t=>u a t j) :=
      (PiLp.continuous_apply 2 (fun _ : Ix3=>ℝ) j).comp uC
    unfold q actualNativeElectricCoefficient Matrix.mulVec dotProduct Matrix.transpose
    exact ((continuous_finsetSum _ fun j _=>(hv j).mul
      (continuous_finsetSum _ fun i _=>(hc i j).mul (En i))).const_mul 2).div_const 2
  refine ⟨{
    s₀ := s₀
    map := actualMarkedPolarRayMap A p
    stays := ?_
    angular_nonzero := ?_
    tailMeasured := (actual_marked_polar_ray_map_measurable A p).aemeasurable
    volumeConstant := κ
    volumeCompare := ?_
    heightRead := ?_
    electric := q
    electricContinuous := ?_
    electricLatePositive := ?_
    rayWritten := ?_ },rfl,rfl,?_,?_⟩
  · intro a t ht
    have h : Real.exp s₀≤‖z a t‖ := by
      rw [actual_spinPolarLog_radius]
      exact Real.exp_le_exp.mpr ht
    have Y := tail (z a t) h
    have Q : actualMarkedPolarRayMap A p (a,t)=e.symm (z a t) := by
      unfold actualMarkedPolarRayMap nullAreaChartExtension
      exact piecewise_eq_of_mem _ _ _ Y.1
    rw [Q]
    exact Y.2
  · intro h
    have J := actualNewton_sphere_area
    change (actualSpinAngularMeasure univ).toReal=4*Real.pi at J
    rw [h,ENNReal.toReal_zero] at J
    linarith only [J,Real.pi_pos]
  · exact actual_spin_the_real_original_dimensional_polar_pushforward_is_bounded_by_the_unscaled_physical_volume_for_every_positive_density_scale A p s₀ (fun y h=>(tail y h).1) κ κ0 density
  · filter_upwards [(Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ici.preimage measurable_snd)).2
      (Filter.Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ici)] with a ha
    exact height a.1 a.2 ha
  · exact qC
  · exact fun a t ht=>late a t ht
  · intro a t ht
    have T : z a t∈e.target := by
      apply (tail (z a t) ?_).1
      rw [actual_spinPolarLog_radius]
      exact Real.exp_le_exp.mpr ht
    obtain ⟨x,ng,der⟩ := actual_spin_registered_polar_coordinate_jet A p a t T
    refine ⟨p,Real.exp t • a.val,x,ng,der,?_⟩
    have r : e (actualMarkedPolarRayMap A p (a,t))=z a t := by
      have Z' : actualMarkedPolarRayMap A p (a,t)=e.symm (z a t) := by
        unfold actualMarkedPolarRayMap nullAreaChartExtension
        exact piecewise_eq_of_mem _ _ _ T
      rw [Z',e.right_inv T]
    rw [r]
    exact hq a t ht

  · exact hq
  · intro a
    exact actual_log_cylinder_signed_error_has_uniform_integral (q a) (qC a) s₀ K s₀p K₀ (PE a)


theorem actual_spin_the_true_registered_weighted_annihilator_rays_have_the_correct_original_volume_constant_at_every_positive_mass_scale
    {A : ActualSpatialMetricAtlas M} (D : ActualSpinEndHeightCover M I)
    (E Z : RestActualSpatialDivergenceField A) (p : M) (s₀ : ℝ)
    (tail : ∀ y : SpaceModel,Real.exp s₀≤‖y‖→y∈(A.chart p).target)
    (κ:ℝ) (κ0:0≤κ)
    (density : ∀ y : SpaceModel,Real.exp s₀≤‖y‖→
      1≤κ*(‖y‖^3*actualHorizontalChartDensity (A.metric p) y))
    (height : ∀ a t,s₀≤t→D.height (actualMarkedPolarRayMap A p (a,t))=t)
    (sy : ∀ y∈(A.chart p).target,∀ i j,A.metric p y i j=A.metric p y j i)
    (po : ∀ y∈(A.chart p).target,∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (lower : ∀ a : GraphUnitSphere,∀ t≥s₀,
      1≤actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p)
        (actualSpinPolarLog (a,t)) (Real.exp t • a.val)) :
    Nonempty (ActualMarkedWeightedOuterRays D E Z GraphUnitSphere actualSpinAngularMeasure) := by
  classical
  let e := A.chart p
  let n := actualPhysicalTransportNativeEPlus E Z p
  let z := fun (a : GraphUnitSphere) t=>actualSpinPolarLog (a,t)
  let s := fun t : ℝ=>max s₀ t
  let u := fun (a : GraphUnitSphere) t=>Real.exp (s t) • a.val
  let q := fun (a : GraphUnitSphere) t=>actualNativeElectricCoefficient (A.metric p) n (z a (s t)) (u a t)/2
  have yt (a : GraphUnitSphere) (t : ℝ) : z a (s t)∈e.target := by
    apply tail
    rw [actual_spinPolarLog_radius]
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  have hq (a : GraphUnitSphere) (t : ℝ) (ht : s₀≤t) :
      actualNativeElectricCoefficient (A.metric p) n (z a t) (Real.exp t • a.val)=2*q a t := by
    have st : s t=t := max_eq_right ht
    unfold q u
    rw [st]
    ring
  refine ⟨{
    s₀ := s₀
    map := actualMarkedPolarRayMap A p
    angular_nonzero := ?_
    tailMeasured := (actual_marked_polar_ray_map_measurable A p).aemeasurable
    volumeConstant := κ
    volumeCompare := ?_
    heightRead := ?_
    electric := q
    electricContinuous := ?_
    electricLatePositive := ?_
    rayWritten := ?_ }⟩
  · intro h
    have J := actualNewton_sphere_area
    change (actualSpinAngularMeasure univ).toReal=4*Real.pi at J
    rw [h,ENNReal.toReal_zero] at J
    linarith only [J,Real.pi_pos]
  · exact actual_spin_the_real_original_dimensional_polar_pushforward_is_bounded_by_the_unscaled_physical_volume_for_every_positive_density_scale A p s₀ tail κ κ0 density
  · filter_upwards [(Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ici.preimage measurable_snd)).2
      (Filter.Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ici)] with a ha
    exact height a.1 a.2 ha
  · intro a
    have sC : Continuous s := continuous_const.max continuous_id
    have uC : Continuous (u a) := (Real.continuous_exp.comp sC).smul continuous_const
    have C := (actual_native_spin_frames_smooth e.target (A.metric p) (A.metricSmooth p) sy po).1
    have En (i : Ix3) : Continuous (fun t=>n (z a (s t)) i) :=
      continuousOn_univ.mp ((actual_physicalTransportNativeEPlus_continuous_on E Z p i sy po).comp
        uC.continuousOn (fun x _=>yt a x))
    have hc (i j : Ix3) : Continuous (fun t=>actualSpinCoframe (A.metric p (z a (s t))) i j) :=
      continuousOn_univ.mp ((C i j).continuousOn.comp uC.continuousOn (fun x _=>yt a x))
    have hv (j : Ix3) : Continuous (fun t=>u a t j) :=
      (PiLp.continuous_apply 2 (fun _ : Ix3=>ℝ) j).comp uC
    unfold q actualNativeElectricCoefficient Matrix.mulVec dotProduct Matrix.transpose
    exact ((continuous_finsetSum _ fun j _=>(hv j).mul
      (continuous_finsetSum _ fun i _=>(hc i j).mul (En i))).const_mul 2).div_const 2
  · intro a t ht
    have W := lower a t ht
    rw [hq a t ht] at W
    linarith only [W]
  · intro a t ht
    have T : z a t∈e.target := by
      apply tail
      rw [actual_spinPolarLog_radius]
      exact Real.exp_le_exp.mpr ht
    obtain ⟨x,ng,der⟩ := actual_spin_registered_polar_coordinate_jet A p a t T
    refine ⟨p,Real.exp t • a.val,x,ng,der,?_⟩
    have r : e (actualMarkedPolarRayMap A p (a,t))=z a t := by
      have Z' : actualMarkedPolarRayMap A p (a,t)=e.symm (z a t) := by
        unfold actualMarkedPolarRayMap nullAreaChartExtension
        exact piecewise_eq_of_mem _ _ _ T
      rw [Z',e.right_inv T]
    rw [r]
    exact hq a t ht

#print axioms actual_spin_the_real_original_growing_rays_have_their_exact_physical_electric_read_and_true_volume_constant_at_every_positive_mass_scale
#print axioms actual_spin_the_true_registered_weighted_annihilator_rays_have_the_correct_original_volume_constant_at_every_positive_mass_scale
end
end EMClassification.Tod3.SpinEnd
