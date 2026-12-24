import integration_tod3.SpinActualMarkedPolarPhysicalVolume

/-! Register the actual weak end for C30R's weighted annihilator.
Continuity uses the actual metric coframe and E_+ field; the true
radial derivative is the derivative of exp(s)ω in the very same chart. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Metric Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators ENNReal NNReal Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {M I : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] [ChartedSpace SpaceModel M] [Fintype I]

theorem actual_spin_native_electric_reads_moving_vector
    (g : SpatialCov2) (E : SpaceModel→Tangent) (x w : SpaceModel) :
    actualNativeElectricCoefficient g E x w=
      2*PairedGeometry.dot3 (E x) ((actualSpinCoframe (g x)).mulVec w.ofLp) := by
  simp only [actualNativeElectricCoefficient,PairedGeometry.dot3,Matrix.mulVec,dotProduct,
    Matrix.transpose_apply,Fin.sum_univ_three]
  ring

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [ChartedSpace SpaceModel M] in
theorem actual_spin_registered_polar_coordinate_jet
    (A : ActualSpatialMetricAtlas M) (p : M) (a : GraphUnitSphere) (t : ℝ)
    (hy : actualSpinPolarLog (a,t)∈(A.chart p).target) :
    actualMarkedPolarRayMap A p (a,t)∈(A.chart p).source ∧
    (∀ᶠ s in 𝓝 t,actualMarkedPolarRayMap A p (a,s)∈(A.chart p).source) ∧
    HasDerivAt (fun s=>A.chart p (actualMarkedPolarRayMap A p (a,s)))
      (Real.exp t • a.val) t := by
  classical
  let e := A.chart p
  let z := fun s=>actualSpinPolarLog (a,s)
  have C : Continuous z := by
    change Continuous (fun s : ℝ=>Real.exp s • a.val)
    exact Real.continuous_exp.smul continuous_const
  have E : ∀ᶠ s in 𝓝 t,z s∈e.target := C.continuousAt.eventually (e.open_target.mem_nhds hy)
  have eq (s : ℝ) (hs : z s∈e.target) :
      actualMarkedPolarRayMap A p (a,s)=e.symm (z s) := by
    unfold actualMarkedPolarRayMap nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ hs
  have eqs : (fun s=>e (actualMarkedPolarRayMap A p (a,s)))=ᶠ[𝓝 t]z :=
    E.mono fun s hs=>(congrArg e (eq s hs)).trans (e.right_inv hs)
  have d : HasDerivAt z (Real.exp t • a.val) t := (Real.hasDerivAt_exp t).smul_const a.val
  exact ⟨(eq t hy).symm ▸ e.map_target hy,E.mono (fun s hs=>(eq s hs).symm ▸ e.map_target hs),
    d.congr_of_eventuallyEq eqs⟩

theorem actual_marked_weighted_rays_of_one_registered_polar_end
    {A : ActualSpatialMetricAtlas M} (D : ActualSpinEndHeightCover M I)
    (E Z : RestActualSpatialDivergenceField A) (p : M) (s₀ : ℝ)
    (tail : ∀ y : SpaceModel,Real.exp s₀≤‖y‖→y∈(A.chart p).target)
    (density : ∀ y : SpaceModel,Real.exp s₀≤‖y‖→
      (1:ℝ)/2≤‖y‖^3*actualHorizontalChartDensity (A.metric p) y)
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
    volumeConstant := 2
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
  · simpa only [ENNReal.ofReal_ofNat] using actual_marked_polar_ray_pushforward_le_true_volume A p s₀ tail density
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

#print axioms actual_spin_native_electric_reads_moving_vector
#print axioms actual_spin_registered_polar_coordinate_jet
#print axioms actual_marked_weighted_rays_of_one_registered_polar_end
end
end EMClassification.Tod3.SpinEnd