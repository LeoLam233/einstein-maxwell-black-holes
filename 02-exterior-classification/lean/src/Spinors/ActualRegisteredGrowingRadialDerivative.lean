import integration_tod3.SpinActualOriginalRadialDefectFromPhysical
import integration_tod3.SpinActualMarkedPolarRayProduction
import integration_tod3.SpinActualOneSidedWeightedRays

/-! The scalar regularizer and its first derivative on a real marked
logarithmic end. The polar planar derivative stays in the original
atlas; integrability holds using the same metric's slot estimate. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford Matrix RestHarmonic PairedGeometry
open scoped Topology ContDiff BigOperators NNReal ENNReal Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000

variable {M : Type*} [TopologicalSpace M]

theorem actual_spinPolarLog_continuous : Continuous actualSpinPolarLog :=
  (Real.continuous_exp.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)

theorem actual_open_half_registered_scalar_radial_derivative_defect
    (A : ActualSpatialMetricAtlas M) (W : Set M) (p : M) (s : ℝ)
    (u : M→ℝ) (us : restActualSpatialWrittenSmooth A u)
    (E : SpaceModel→Tangent) (G : M→ℝ) (e : GraphUnitSphere→ℝ→ℝ)
    (tail : ∀ y : SpaceModel,Real.exp s≤‖y‖→y∈A.halfWrittenTarget W p)
    (sy : ∀ y∈(A.chart p).target,∀ i j,A.metric p y i j=A.metric p y j i)
    (po : ∀ y∈(A.chart p).target,∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (slots : ∀ y : SpaceModel,Real.exp s≤‖y‖→∀ i j,|(‖y‖^2 • A.metric p y) i j|≤2)
    (electric : ∀ a t,s≤t→
      let y := actualSpinPolarLog (a,t)
      actualNativeElectricCoefficient (A.metric p) E y y=2*e a t)
    (er : ∀ y∈A.halfWrittenTarget W p,G ((A.chart p).symm y)=
      scalarGradError (u ((A.chart p).symm y))
        (actualNativeFrameD (A.metric p) (u ∘ (A.chart p).symm) y) (E y)) :
    let U := fun a t=>u (actualMarkedPolarRayMap A p (a,t))
    let V := fun a t=>let y := actualSpinPolarLog (a,t); (fderiv ℝ (u ∘ (A.chart p).symm) y) y
    (∀ a t,s≤t→HasDerivAt (U a) (V a t) t) ∧
    ContinuousOn (fun z : GraphUnitSphere×ℝ=>V z.1 z.2) {z|s≤z.2} ∧
    (∀ a t,s≤t→(2*V a t-U a t*e a t)^2≤18*G (actualMarkedPolarRayMap A p (a,t))) := by
  intro U V
  let d := A.chart p
  let f := u ∘ d.symm
  let h := A.metric p
  let T := {z : GraphUnitSphere×ℝ|s≤z.2}
  have fs : ContDiffOn ℝ ∞ f d.target := us p
  have yr (a : GraphUnitSphere) (t : ℝ) (st : s≤t) :
      Real.exp s≤‖actualSpinPolarLog (a,t)‖ := by
    rw [actual_spinPolarLog_radius]
    exact Real.exp_le_exp.mpr st
  have C : MapsTo actualSpinPolarLog T d.target := fun z hz=>(tail _ (yr z.1 z.2 hz)).1
  have φ (a : GraphUnitSphere) (t : ℝ) (ht : s≤t) :
      actualMarkedPolarRayMap A p (a,t)=d.symm (actualSpinPolarLog (a,t)) := by
    classical
    unfold actualMarkedPolarRayMap nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ (C ht)
  refine ⟨?_,?_,?_⟩
  · intro a t st
    let y := actualSpinPolarLog (a,t)
    have yc : y∈d.target := C st
    have Ud : DifferentiableAt ℝ f y :=
      ((fs y yc).contDiffAt (d.open_target.mem_nhds yc)).differentiableAt (by simp)
    have b : HasDerivAt (fun r=>actualSpinPolarLog (a,r)) y t :=
      (Real.hasDerivAt_exp t).smul_const a.val
    have q : HasDerivAt (f ∘ fun r=>actualSpinPolarLog (a,r)) ((fderiv ℝ f y) y) t :=
      Ud.hasFDerivAt.comp_hasDerivAt t b
    have K : ∀ᶠ r in 𝓝 t,actualSpinPolarLog (a,r)∈d.target :=
      (Real.continuous_exp.smul (continuous_const : Continuous fun _ : ℝ=>a.val)).continuousAt.eventually
        (d.open_target.mem_nhds yc)
    refine q.congr_of_eventuallyEq (K.mono fun r hr=>?_ )
    change u (actualMarkedPolarRayMap A p (a,r))=u (d.symm (actualSpinPolarLog (a,r)))
    apply congrArg u
    classical
    unfold actualMarkedPolarRayMap nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ hr
  · exact ((fs.continuousOn_fderiv_of_isOpen d.open_target (by simp)).comp
      actual_spinPolarLog_continuous.continuousOn C).clm_apply actual_spinPolarLog_continuous.continuousOn
  · intro a t st
    let y := actualSpinPolarLog (a,t)
    have yc : y∈d.target := C st
    have Wc := tail y (yr a t st)
    have y₀ : 0<‖y‖ := by unfold y; rw [actual_spinPolarLog_radius]; exact Real.exp_pos _
    have sq : sq3 ((actualSpinCoframe (h y)).mulVec y.ofLp)≤18 := by
      rw [actual_spin_physical_frame_norm_same_metric (h y) y.ofLp (sy y yc) (po y yc)]
      exact actual_scaled_h_real_upper_slots_price_true_end_radial_speed h y y₀ (slots y (yr a t st))
    have N := actual_native_radial_defect_paid_by_same_scalar_gradient h E f y y (sy y yc) (po y yc) 18 sq
    have elec : actualNativeElectricCoefficient h E y y/2=e a t := by
      rw [electric a t st]; ring
    rw [elec] at N
    change (2*(fderiv ℝ f y) y-u (actualMarkedPolarRayMap A p (a,t))*e a t)^2≤
      18*G (actualMarkedPolarRayMap A p (a,t))
    rw [φ a t st,er y Wc]
    exact N

#print axioms actual_spinPolarLog_continuous
#print axioms actual_open_half_registered_scalar_radial_derivative_defect
end
end EMClassification.Tod3.SpinEnd
