import integration_tod3.SpinActualTheTrueDistinguishedGrowingSpinorAndItsWeightedDiracErrorAreConstructedFromTheOriginalEndMetricJet
import integration_tod3.SpinActualMarkedWeightedDiracRange
import integration_tod3.SpinActualPhysicalCutoffGradient

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold ENNReal NNReal Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_one_constant_change_of_test_amplitude_alone_commutes_with_the_true_Dirac_operator_in_the_unscaled_old_spatial_metric
    (F:ActualC30RMarkedSpinLift A) (ψ:∀x,F.PhysicalFiber x) (S:F.SmoothSection ψ) (μ:ℝ):
    F.SmoothSection (F.sectionScale μ ψ) ∧ F.sectionSupport (F.sectionScale μ ψ)⊆F.sectionSupport ψ ∧
    F.physicalDirac (F.sectionScale μ ψ)=F.sectionScale μ (F.physicalDirac ψ) ∧
    (∀x,F.squaredNorm (F.sectionScale μ ψ x)=μ^2*F.squaredNorm (ψ x)) ∧
    (∀x,F.squaredNorm (F.physicalDirac (F.sectionScale μ ψ) x)=μ^2*F.squaredNorm (F.physicalDirac ψ x)):=by
  have scale (ζ:∀x,F.PhysicalFiber x) (x:M):F.squaredNorm (F.sectionScale μ ζ x)=μ^2*F.squaredNorm (ζ x):=by
    let p:ActualC30RMarkedSpinLift.WrittenChart A x:=⟨x,A.memSource x⟩
    rw [F.squaredNorm_same_true_frame p,F.read_sectionScale,actual_true_sqSpin_real_mul,←F.squaredNorm_same_true_frame p]
  have d:=F.physicalDirac_sectionScale (F.smooth_is_C1 S) μ
  refine ⟨(fun p i=>((S p i).const_smul μ).congr (fun _ hy=>congrFun (F.writtenSection_scale_in_target μ ψ p hy) i)),?_,d,scale ψ,fun x=>by rw [d];exact scale _ _⟩
  apply closure_minimal _ isClosed_closure
  intro x h
  by_contra r
  have z:ψ x=F.realZero x:=not_ne_iff.mp (fun H=>r (subset_closure H))
  let p:ActualC30RMarkedSpinLift.WrittenChart A x:=⟨x,A.memSource x⟩
  have e:F.read p (F.sectionScale μ ψ x)=F.read p (F.realZero x):=by rw [F.read_sectionScale,z,F.read_realZero,smul_zero]
  exact h ((F.chartEquiv p).injective e)

variable [MeasurableSpace M]
theorem actual_spin_the_single_real_unscaled_metric_keeps_the_true_weighted_Dirac_source_the_native_seed_trace_and_all_escaping_physical_rays_in_the_mass_units_of_H
    {f:Filter M} (F:ActualC30RMarkedSpinLift A) (B:ActualSpinBorelPartition A) (weight:Measure M)
    (ψ:∀x,F.PhysicalFiber x) (S:F.SmoothSection ψ) (L:MemLp (B.readHilbert F (F.physicalDirac ψ)) 2 weight)
    (Λ r s:M→ℝ) (μ:ℝ) (mp:0<μ) (c k:ℝ)
    (trace:∀ᶠx in f,F.squaredNorm (ψ x)=(Λ x)^2)
    (err:∀ᶠx in f,Real.sqrt (F.squaredNorm (F.physicalDirac ψ x))≤c*Real.exp (-k*s x))
    (cal:Tendsto (fun x=>Λ x/r x) f (𝓝 μ⁻¹)):
    let P:=F.sectionScale μ ψ
    F.SmoothSection P ∧ F.sectionSupport P⊆F.sectionSupport ψ ∧ MemLp (B.readHilbert F (F.physicalDirac P)) 2 weight ∧
    (∀ᶠx in f,F.squaredNorm (P x)=(μ*Λ x)^2) ∧
    (∀ᶠx in f,Real.sqrt (F.squaredNorm (F.physicalDirac P x))≤(μ*c)*Real.exp (-k*s x)) ∧
    Tendsto (fun x=>(μ*Λ x)/r x) f (𝓝 1):=by
  intro P
  obtain ⟨sm,supp,d,q,dq⟩:=actual_spin_one_constant_change_of_test_amplitude_alone_commutes_with_the_true_Dirac_operator_in_the_unscaled_old_spatial_metric F ψ S μ
  refine ⟨sm,supp,?_,trace.mono (fun x hx=>by rw [q,hx,mul_pow]),err.mono (fun x hx=>?_),(by simpa only [mul_inv_cancel₀ mp.ne',mul_div_assoc] using cal.const_mul μ)⟩
  · change MemLp (B.readHilbert F (F.physicalDirac (F.sectionScale μ ψ))) 2 weight
    rw [d]
    have eq:B.readHilbert F (F.sectionScale μ (F.physicalDirac ψ))=fun x=>μ • B.readHilbert F (F.physicalDirac ψ) x:=funext (B.readHilbert_sectionScale F μ _)
    rw [eq]
    exact L.const_smul μ
  · change Real.sqrt (F.squaredNorm (F.physicalDirac (F.sectionScale μ ψ) x))≤_
    rw [dq,Real.sqrt_mul (sq_nonneg μ),Real.sqrt_sq mp.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left hx mp.le

theorem actual_spin_the_unscaled_full_Ernst_Maxwell_boundary_error_is_multiplied_by_exactly_the_same_mass_as_the_seed
    {Y:Type*} {f:Filter Y} (h:SpatialCov2) (lambdaH:SpaceModel→ℝ) (y:Y→SpaceModel) (E:Y→V3)
    (μ:ℝ) (smooth:∀ᶠx in f,DifferentiableAt ℝ lambdaH (y x))
    (raw:Tendsto (fun x=>lambdaH (y x) • E x-actualNativeFrameD h lambdaH (y x)) f (𝓝 0)):
    Tendsto (fun x=>(μ*lambdaH (y x)) • E x-actualNativeFrameD h (fun z=>μ*lambdaH z) (y x)) f (𝓝 0):=by
  have lim:=raw.const_smul μ
  rw [smul_zero] at lim
  apply lim.congr'
  filter_upwards [smooth] with x sx
  let L : ℝ→L[ℝ]ℝ := μ • ContinuousLinearMap.id ℝ ℝ
  have L_apply (r : ℝ) : L r=μ*r := by simp [L,smul_eq_mul]
  have d : fderiv ℝ (fun z=>μ*lambdaH z) (y x)=L.comp (fderiv ℝ lambdaH (y x)) := by
    have same := (L.hasFDerivAt.comp (y x) sx.hasFDerivAt).fderiv
    change fderiv ℝ (fun z=>L (lambdaH z)) (y x)=_ at same
    simpa only [L_apply] using same
  have part : (fun i=>normCutSpatialPartial (fun z=>μ*lambdaH z) (y x) i)=
      μ • (fun i=>normCutSpatialPartial lambdaH (y x) i) := by
    funext i
    change (fderiv ℝ (fun z=>μ*lambdaH z) (y x)) (endUnitAxis i)=
      μ*(fderiv ℝ lambdaH (y x)) (endUnitAxis i)
    simpa only [ContinuousLinearMap.comp_apply,L_apply] using
      congrArg (fun V : SpaceModel→L[ℝ]ℝ=>V (endUnitAxis i)) d
  have eq : actualNativeFrameD h (fun z=>μ*lambdaH z) (y x)=μ • actualNativeFrameD h lambdaH (y x) := by
    unfold actualNativeFrameD actualNativeFrameCovector
    rw [part,Matrix.mulVec_smul]
  change μ • (lambdaH (y x) • E x-actualNativeFrameD h lambdaH (y x))=
    (μ*lambdaH (y x)) • E x-actualNativeFrameD h (fun z=>μ*lambdaH z) (y x)
  rw [eq,smul_sub,smul_smul]
#print axioms actual_spin_one_constant_change_of_test_amplitude_alone_commutes_with_the_true_Dirac_operator_in_the_unscaled_old_spatial_metric
#print axioms actual_spin_the_single_real_unscaled_metric_keeps_the_true_weighted_Dirac_source_the_native_seed_trace_and_all_escaping_physical_rays_in_the_mass_units_of_H
#print axioms actual_spin_the_unscaled_full_Ernst_Maxwell_boundary_error_is_multiplied_by_exactly_the_same_mass_as_the_seed
end
end EMClassification.Tod3.SpinEnd
