import integration_tod3.SpinActualMarkedWeightedRayRigidity
import integration_tod3.SpinActualOpenHalfMeasure

/-! The actual reflected double's radial observer is attached to
one physical open half only. Weighted spin norms still use the
unchanged whole-double volume and spinor. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SpinWeak
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

structure ActualMarkedOneSidedRays
    (D : ActualSpinEndHeightCover M I) (W : Set M) (E : M→SpaceModel→Tangent)
    (Y : Type*) [MeasurableSpace Y] (μ : Measure Y) where
  s₀ : ℝ
  map : Y×ℝ→M
  stays : ∀ a t,t∈Ici s₀→map (a,t)∈W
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
    actualNativeElectricCoefficient (A.metric p) (E p)
      (A.chart p (map (a,t))) w=2*electric a t

theorem ActualMarkedOneSidedRays.actual_original_double_norm_zero_on_one_true_half_ray
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {D : ActualSpinEndHeightCover M I} {W : Set M} {E : M→SpaceModel→Tangent}
    (C : ActualMarkedOneSidedRays (A:=A) D W E Y μ)
    (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ)
    (L : MemLp (B.readHilbert F ξ) 2 (SpinWeightedMeasure A.volume D.markedWeight))
    (sym : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (diff : ∀ p y,y∈A.halfWrittenTarget W p→
      actualNativeFrameD (A.metric p) ((fun x=>F.squaredNorm (ξ x)) ∘ (A.chart p).symm) y=
        (2*F.squaredNorm (ξ ((A.chart p).symm y))) • E p y) :
    ∃ a,F.squaredNorm (ξ (C.map (a,C.s₀)))=0 := by
  let U := fun x=>F.squaredNorm (ξ x)
  let ν := μ.prod (volume.restrict (Ici C.s₀))
  let G := fun x=>(D.markedWeight x:ℝ)*U x
  have US : restActualSpatialWrittenSmooth A U := F.actual_marked_norm_smooth_square ξ ξs
  have intU : Integrable G A.volume := by
    have M := B.readHilbert_measurable_of_written_continuous F ξ (fun p i=>(ξs p i).continuousOn)
    have I := (memLp_two_iff_integrable_sq_norm M.stronglyMeasurable.aestronglyMeasurable).mp L
    have J := (integrable_withDensity_iff_integrable_coe_smul D.markedWeight_continuous.measurable).mp I
    convert J using 1
    funext x
    change (D.markedWeight x:ℝ)*U x=(D.markedWeight x:ℝ)*‖B.readHilbert F ξ x‖^2
    rw [B.readHilbert_norm_sq_same_fibre]
  have Wm : Integrable G (Measure.map C.map ν) :=
    (intU.smul_measure (by simp : ENNReal.ofReal C.volumeConstant≠⊤)).mono_measure C.volumeCompare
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
    have yw : y∈A.halfWrittenTarget W p := by
      refine ⟨yt,?_⟩
      change e.symm (e (C.map (a,t)))∈W
      rw [e.left_inv pt]
      exact C.stays a t ht
    have D₀ := diff p y yw
    change actualNativeFrameD (A.metric p) (U ∘ e.symm) y=
      (2*U (e.symm (e (C.map (a,t))))) • E p y at D₀
    rw [e.left_inv pt] at D₀
    exact actual_physical_squared_amplitude_derivative_on_a_written_ray U p (fun s=>C.map (a,s)) t
      (C.electric a t) w pt g hw Ud (E p) (sym p y yt)
      (pos p y yt) D₀ q
  exact actual_weighted_parallel_amplitude_zero_on_one_true_cylindrical_ray μ C.angular_nonzero C.s₀
    (fun a t=>U (C.map (a,t))) C.electric C.electricContinuous C.electricLatePositive
    (fun a=>F.actual_marked_squaredNorm_nonnegative (ξ (C.map (a,C.s₀)))) du I

#print axioms ActualMarkedOneSidedRays.actual_original_double_norm_zero_on_one_true_half_ray
end
end EMClassification.Tod3.SpinEnd