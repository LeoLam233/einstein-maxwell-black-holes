import integration_tod3.SpinActualOneSidedWeightedRays
import integration_tod3.SpinActualReflectedMetricFacts

/-! The copied distinguished rays are the reflections of the
original distinguished rays, not fresh rays with an independently
assumed positive electromagnetic coefficient. The same weight
and the actual reflected volume transport their lower bound. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualMarkedOneSidedRays.actual_reflected_same_height_and_coefficient_rays
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {D : ActualSpinEndHeightCover M I} {W : Set M} {E : M→SpaceModel→Tangent}
    (C : ActualMarkedOneSidedRays (A:=A) D W E Y μ)
    (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (ht : ∀ x,D.height (ρ x)=D.height x)
    (E' : M→SpaceModel→Tangent)
    (dual : ∀ p q x,x∈W→x∈(A.chart p).source→ρ x∈(A.chart q).source→
      ∀ w : SpaceModel,
        let f := A.chart q ∘ ρ ∘ (A.chart p).symm
        actualNativeElectricCoefficient (A.metric q) (E' q) (A.chart q (ρ x))
          (fderiv ℝ f (A.chart p x) w)=
            actualNativeElectricCoefficient (A.metric p) (E p) (A.chart p x) w) :
    ∃ C' : ActualMarkedOneSidedRays (A:=A) D (ρ '' W) E' Y μ,
      C'.s₀=C.s₀ ∧ C'.map=ρ ∘ C.map ∧ C'.electric=C.electric := by
  let ν := μ.prod (volume.restrict (Ici C.s₀))
  let γ := ρ ∘ C.map
  have V := H.actual_reflection_preserves_own_physical_volume
  have γm : AEMeasurable γ ν := ρ.continuous.measurable.comp_aemeasurable C.tailMeasured
  have MM : Measure.map γ ν=Measure.map ρ (Measure.map C.map ν) := by
    ext S Sm
    rw [Measure.map_apply_of_aemeasurable γm Sm,Measure.map_apply ρ.continuous.measurable Sm,
      Measure.map_apply_of_aemeasurable C.tailMeasured (ρ.continuous.measurable Sm)]
    rfl
  have comp : Measure.map γ ν≤ENNReal.ofReal C.volumeConstant • A.volume := by
    rw [MM]
    apply (Measure.map_mono C.volumeCompare V.measurable).trans_eq
    ext S hS
    simp only [Measure.map_apply V.measurable hS,Measure.smul_apply]
    rw [←Measure.map_apply V.measurable hS,V.map_eq]
  refine ⟨{
    s₀ := C.s₀
    map := γ
    stays := fun a t h=>⟨C.map (a,t),C.stays a t h,rfl⟩
    angular_nonzero := C.angular_nonzero
    tailMeasured := γm
    volumeConstant := C.volumeConstant
    volumeCompare := comp
    heightRead := C.heightRead.mono (fun z hz=>by change D.height (ρ (C.map z))=z.2; rw [ht,hz])
    electric := C.electric
    electricContinuous := C.electricContinuous
    electricLatePositive := C.electricLatePositive
    rayWritten := ?_ },rfl,rfl,rfl⟩
  intro a t tt
  obtain ⟨p,w,pt,g,hw,q⟩ := C.rayWritten a t tt
  let x := C.map (a,t)
  let e := A.chart p
  let g₀ := fun s=>C.map (a,s)
  let q' := ρ x
  let l := A.chart q'
  let f := l ∘ ρ ∘ e.symm
  have px : x∈e.source := pt
  have qx : ρ x∈l.source := A.memSource q'
  have dt : DifferentiableAt ℝ f (e x) := H.actual_written_regular p q' x px qx
  have cg : ContinuousAt g₀ t := by
    have W : ContinuousAt (fun s : ℝ=>e (g₀ s)) t := hw.continuousAt
    have E₀ : ContinuousAt e.symm (e (g₀ t)) :=
      e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source px))
    have J : ContinuousAt (fun s : ℝ=>e.symm (e (g₀ s))) t := (ContinuousAt.comp (f := fun s : ℝ=>e (g₀ s)) E₀ W)
    exact J.congr_of_eventuallyEq (g.mono fun _ h=>(e.left_inv h).symm)
  have C' : ∀ᶠ s in 𝓝 t,ρ (g₀ s)∈l.source :=
    (ρ.continuous.continuousAt.comp cg).eventually (l.open_source.mem_nhds qx)
  have d := dt.hasFDerivAt.comp_hasDerivAt t hw
  have germ : (fun s=>f (e (g₀ s)))=ᶠ[𝓝 t](fun s=>l (ρ (g₀ s))) := by
    filter_upwards [g] with s hs
    change l (ρ (e.symm (e (g₀ s))))=l (ρ (g₀ s))
    rw [e.left_inv hs]
  refine ⟨q',fderiv ℝ f (e x) w,qx,C',d.congr_of_eventuallyEq germ.symm,?_⟩
  exact (dual p q' x (C.stays a t tt) px qx w).trans q

#print axioms ActualMarkedOneSidedRays.actual_reflected_same_height_and_coefficient_rays
end
end EMClassification.Tod3.SpinEnd