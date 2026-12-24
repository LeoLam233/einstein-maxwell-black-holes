import integration_tod3.SpinActualMarkedCompactSameAmplitude
import integration_tod3.SpinActualWeightedRayExcludesParallelAmplitude

/-! The regularized compact tests have already forced the genuine
smooth physical amplitude equation. On a registered far ray it
differentiates the very same squared spin norm. Its given actual
weight then excludes a nonzero amplitude on almost every ray. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SpinWeak
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

omit [ChartedSpace SpaceModel M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] in
theorem actual_physical_squared_amplitude_derivative_on_a_written_ray
    (U : M→ℝ) (p : M) (γ : ℝ→M) (t q : ℝ) (w : SpaceModel)
    (pt : γ t∈(A.chart p).source)
    (inChart : ∀ᶠ s in 𝓝 t,γ s∈(A.chart p).source)
    (wγ : HasDerivAt ((A.chart p) ∘ γ) w t)
    (Ud : DifferentiableAt ℝ (U ∘ (A.chart p).symm) (A.chart p (γ t)))
    (E : SpaceModel→Tangent)
    (sym : ∀ i j,A.metric p (A.chart p (γ t)) i j=A.metric p (A.chart p (γ t)) j i)
    (pos : ∀ u : Tangent,u≠0→0<spinPhysicalQuadratic (A.metric p (A.chart p (γ t))) u)
    (D : actualNativeFrameD (A.metric p) (U ∘ (A.chart p).symm) (A.chart p (γ t))=
      (2*U (γ t)) • E (A.chart p (γ t)))
    (Eq : actualNativeElectricCoefficient (A.metric p) E (A.chart p (γ t)) w=2*q) :
    HasDerivAt (U ∘ γ) (2*q*U (γ t)) t := by
  let e := A.chart p
  let y := e (γ t)
  have ZZ : U (e.symm y)=U (γ t) := congrArg U (e.left_inv pt)
  have DU := (Ud.hasFDerivAt.comp_hasDerivAt t wγ)
  have V := actual_native_parallel_amplitude_axis_to_true_direction
    (A.metric p) E (U ∘ e.symm) y sym pos (by rwa [Function.comp_apply,ZZ]) w
  rw [Eq,Function.comp_apply,ZZ] at V
  rw [V] at DU
  have H : (U ∘ γ)=ᶠ[𝓝 t]((U ∘ e.symm) ∘ ((A.chart p) ∘ γ)) :=
    inChart.mono (fun s hs=>(congrArg U (e.left_inv hs)).symm)
  exact DU.congr_of_eventuallyEq H

structure ActualMarkedWeightedOuterRays
    (D : ActualSpinEndHeightCover M I) (E Z : RestActualSpatialDivergenceField A)
    (Y : Type*) [MeasurableSpace Y] (μ : Measure Y) where
  s₀ : ℝ
  map : Y×ℝ→M
  angular_nonzero : μ univ≠0
  tailMeasured : AEMeasurable map (μ.prod (volume.restrict (Ici s₀)))
  volumeConstant : ℝ
  volumeCompare : Measure.map map (μ.prod (volume.restrict (Ici s₀)))≤
    ENNReal.ofReal volumeConstant • A.volume
  heightRead : ∀ᵐ z ∂(μ.prod (volume.restrict (Ici s₀))),D.height (map z)=z.2
  electric : Y→ℝ→ℝ
  electricContinuous : ∀ a,Continuous (electric a)
  electricLatePositive : ∀ a t,t∈Ici s₀→1/2≤electric a t
  rayWritten : ∀ a t,t∈Ici s₀→∃ (p : M) (w : SpaceModel),
    map (a,t)∈(A.chart p).source ∧
    (∀ᶠ s in 𝓝 t,map (a,s)∈(A.chart p).source) ∧
    HasDerivAt (fun s=>A.chart p (map (a,s))) w t ∧
    actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p)
      (A.chart p (map (a,t))) w=2*electric a t

theorem ActualMarkedWeightedOuterRays.actual_original_weighted_spin_norm_zero_on_one_ray
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {D : ActualSpinEndHeightCover M I} {E Z : RestActualSpatialDivergenceField A}
    (C : ActualMarkedWeightedOuterRays D E Z Y μ)
    (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ)
    (L : MemLp (B.readHilbert F ξ) 2 (SpinWeightedMeasure A.volume D.markedWeight))
    (sym : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (diff : ∀ p y,y∈(A.chart p).target→
      actualNativeFrameD (A.metric p) ((fun x=>F.squaredNorm (ξ x)) ∘ (A.chart p).symm) y=
        (2*F.squaredNorm (ξ ((A.chart p).symm y))) • actualPhysicalTransportNativeEPlus E Z p y) :
    ∃ a,F.squaredNorm (ξ (C.map (a,C.s₀)))=0 := by
  let U := fun x=>F.squaredNorm (ξ x)
  let ν := μ.prod (volume.restrict (Ici C.s₀))
  let G := fun x=>(D.markedWeight x:ℝ)*U x
  have US : restActualSpatialWrittenSmooth A U := F.actual_marked_norm_smooth_square ξ ξs
  have W : Integrable G A.volume := by
    have M := B.readHilbert_measurable_of_written_continuous F ξ (fun p i=>(ξs p i).continuousOn)
    have I := (memLp_two_iff_integrable_sq_norm M.stronglyMeasurable.aestronglyMeasurable).mp L
    have J := (integrable_withDensity_iff_integrable_coe_smul D.markedWeight_continuous.measurable).mp I
    convert J using 1
    funext x
    change (D.markedWeight x:ℝ)*U x=(D.markedWeight x:ℝ)*‖B.readHilbert F ξ x‖^2
    rw [B.readHilbert_norm_sq_same_fibre]
  have Wm : Integrable G (Measure.map C.map ν) :=
    (W.smul_measure (by simp : ENNReal.ofReal C.volumeConstant≠⊤)).mono_measure C.volumeCompare
  have Wn : Integrable (G ∘ C.map) ν :=
    (integrable_map_measure Wm.aestronglyMeasurable C.tailMeasured).mp Wm
  have I : Integrable (fun z : Y×ℝ=>(1+z.2)⁻¹^2*U (C.map z)) ν := by
    refine Wn.congr ?_
    filter_upwards [C.heightRead] with z h
    change ((1+D.height (C.map z))^2)⁻¹*U (C.map z)=(1+z.2)⁻¹^2*U (C.map z)
    rw [h,inv_pow]
  have du (a : Y) (t : ℝ) (ht : t∈Ici C.s₀) :
      HasDerivAt (fun s=>U (C.map (a,s))) (2*C.electric a t*U (C.map (a,t))) t := by
    obtain ⟨p,w,pt,g,hw,q⟩ := C.rayWritten a t ht
    let e := A.chart p
    let y := e (C.map (a,t))
    have yt : y∈e.target := e.map_source pt
    have Ud : DifferentiableAt ℝ (U ∘ e.symm) y :=
      (((US p) y yt).contDiffAt (e.open_target.mem_nhds yt)).differentiableAt (by simp)
    have D₀ := diff p y yt
    change actualNativeFrameD (A.metric p) (U ∘ e.symm) y=
      (2*U (e.symm (e (C.map (a,t))))) • actualPhysicalTransportNativeEPlus E Z p y at D₀
    rw [e.left_inv pt] at D₀
    exact actual_physical_squared_amplitude_derivative_on_a_written_ray U p (fun s=>C.map (a,s)) t
      (C.electric a t) w pt g hw Ud (actualPhysicalTransportNativeEPlus E Z p) (sym p y yt)
      (pos p y yt) D₀ q
  exact actual_weighted_parallel_amplitude_zero_on_one_true_cylindrical_ray μ C.angular_nonzero C.s₀
    (fun a t=>U (C.map (a,t))) C.electric C.electricContinuous C.electricLatePositive
    (fun a=>F.actual_marked_squaredNorm_nonnegative (ξ (C.map (a,C.s₀)))) du I

#print axioms actual_physical_squared_amplitude_derivative_on_a_written_ray
#print axioms ActualMarkedWeightedOuterRays.actual_original_weighted_spin_norm_zero_on_one_ray
end
end EMClassification.Tod3.SpinEnd