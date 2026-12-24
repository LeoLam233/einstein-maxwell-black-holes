import integration_tod3.SpinActualSameCorrectedSeedRadialEndpoint
import integration_tod3.SpinActualOriginalRegisteredScalarRadialPacket
import integration_tod3.SpinActualGrowingSamePhysicalAnnularCoreMass

/-! The actual growing corrected seed and its own folded scalar
defect force nonzero compact-core mass, with no separately
prescribed radial data or independently chosen regularizer. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization RestHarmonic PairedGeometry
open scoped Topology ContDiff BigOperators NNReal ENNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualMarkedOneSidedRays.actual_own_folded_growth_forces_true_fixed_core_mass
    {D : ActualSpinEndHeightCover M I} {W : Set M} {E : M→SpaceModel→Tangent}
    (C : ActualMarkedOneSidedRays (A:=A) D W E GraphUnitSphere actualSpinAngularMeasure)
    (p : M) (i : I) (Cmap : C.map=actualMarkedPolarRayMap A p)
    (Wm : MeasurableSet W) (U : Set M) (Um : MeasurableSet U) (Uc : IsCompact (closure U))
    (ann : ∀ a t,t∈Ioc C.s₀ (C.s₀+1)→C.map (a,t)∈U)
    (F : ActualC30RMarkedSpinLift A)
    (ψ₀ : ∀ x,F.PhysicalFiber x) (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (ψS : ∀ n,F.SmoothSection (ψ n))
    (inverse : ∀ j,ContMDiffOn CutModel CutModel ∞ (A.chart j).symm (A.chart j).target)
    (Λ : M→ℝ)
    (tag : ∀ a,∀ᶠ t in atTop,C.map (a,t)∈D.tail i ∧ D.depth i (C.map (a,t))=t)
    (same : ∀ n,∀ᶠ x in D.markedEndFilter i,ψ n x=ψ₀ x)
    (seed : ∀ᶠ x in D.markedEndFilter i,F.squaredNorm (ψ₀ x)=(Λ x)^2)
    (Λlim : ∀ a,Tendsto (fun t=>Λ (C.map (a,t))*Real.exp (-t)) atTop (𝓝 1))
    (E₀ : ℝ) (Ed : ∀ a,IntegrableOn (fun t=>C.electric a t-1) (Ici C.s₀))
    (Eprice : ∀ a,(∫ t in Ici C.s₀,|C.electric a t-1|)≤E₀)
    (tail : ∀ y : SpaceModel,Real.exp C.s₀≤‖y‖→y∈A.halfWrittenTarget W p)
    (Ec : ∀ j,ContinuousOn (fun y=>E p y j) (A.halfWrittenTarget W p))
    (sy : ∀ y∈(A.chart p).target,∀ j k,A.metric p y j k=A.metric p y k j)
    (po : ∀ y∈(A.chart p).target,∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (slots : ∀ y : SpaceModel,Real.exp C.s₀≤‖y‖→∀ j k,|(‖y‖^2 • A.metric p y) j k|≤2)
    (electric : ∀ a t,C.s₀≤t→
      let y := actualSpinPolarLog (a,t)
      actualNativeElectricCoefficient (A.metric p) (E p) y y=2*C.electric a t)
    (g : ℕ→M→ℝ) (g₀ : ∀ n x,x∈W→0≤g n x)
    (gI : ∀ n,IntegrableOn (g n) W A.volume)
    (gL : Tendsto (fun n=>∫ x in W,g n x ∂A.volume) atTop (𝓝 0)) :
    let ε := fun n : ℕ=>((n:ℝ)+1)⁻¹
    let τ := fun n x=>ε n*(D.markedWeight x:ℝ)
    let v := fun n x=>F.markedPhysicalSpinRegularizer (τ n) (ψ n) x
    (∀ n y,y∈A.halfWrittenTarget W p→g n ((A.chart p).symm y)=
      scalarGradError (v n ((A.chart p).symm y))
        (actualNativeFrameD (A.metric p) (v n ∘ (A.chart p).symm) y) (E p y)) →
    ∃ γ : ℝ,0<γ ∧ ∀ᶠ n in atTop,
      γ≤F.actualGrowingCoreUnscaledL2 (A.volume.restrict U) (τ n) (ψ n) := by
  intro ε τ v er
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have ε₀ (n : ℕ) : 0<ε n := by unfold ε; positivity
  have εL : Tendsto ε atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    apply Filter.tendsto_atTop.mpr
    intro R
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop R] with n hn
    change R≤(n:ℝ)+1
    linarith only [hn]
  have τ₀ (n : ℕ) (x : M) : 0<τ n x :=
    mul_pos (ε₀ n) (D.actual_marked_seed_weight_at_most_one x).1
  have τU (n : ℕ) (x : M) : τ n x≤ε n :=
    (mul_le_mul_of_nonneg_left (D.actual_marked_seed_weight_at_most_one x).2 (ε₀ n).le).trans_eq (mul_one _)
  have τS (n : ℕ) : ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n) := by
    intro j
    exact contDiffOn_const.mul ((D.markedWeight_written_smooth inverse) j)
  have τC (n : ℕ) : Continuous (τ n) := (NNReal.continuous_coe.comp D.markedWeight_continuous).const_mul _
  have vS (n : ℕ) : restActualSpatialWrittenSmooth A (v n) :=
    (F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n) (τS n) (τ₀ n) (ψS n)).1
  have vC (n : ℕ) : Continuous (v n) :=
    Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
      ((F.physical_squaredNorm_continuous_from_native_tests (ψ n) (fun j k=>(ψS n j k).continuousOn)).add ((τC n).pow 2)))
  have qC (n : ℕ) : Continuous (F.actualGrowingCoreAmplitude (τ n) (ψ n)) := by
    have Q := F.actual_marked_normalized_spinor_smooth (τ n) (ψ n) (τS n) (τ₀ n) (ψS n)
    exact Real.continuous_sqrt.comp (F.physical_squaredNorm_continuous_from_native_tests _
      (fun j k=>(Q j k).continuousOn))
  let dv := fun n a t=>let y := actualSpinPolarLog (a,t); (fderiv ℝ (v n ∘ (A.chart p).symm) y) y
  have pkt (n : ℕ) := C.actual_original_registered_scalar_radial_packet p Cmap (v n) (vS n) (g n)
    tail Ec sy po slots electric (er n)
  have lim := C.actual_same_corrected_growing_spinor_preserves_prescribed_endpoint actualSpinAngularMeasure i
    F ψ₀ ψ Λ tag same seed Λlim Ed ε ε₀
  exact C.actual_growing_same_Book_spinor_has_positive_unscaled_core_mass actualSpinAngularMeasure Wm U Um ann
    F ψ τ τ₀ ε (fun n x _=>τU n x) εL E₀ Ed Eprice g g₀ gI gL dv 18 (by norm_num)
    (fun n=>(((vC n).pow 2).continuousOn.integrableOn_compact Uc).mono_set subset_closure)
    (fun n=>(((qC n).pow 2).continuousOn.integrableOn_compact Uc).mono_set subset_closure)
    (fun n=>(pkt n).2.1) (fun n=>(pkt n).1) lim (fun n=>(pkt n).2.2.1) (fun n=>(pkt n).2.2.2)

#print axioms ActualMarkedOneSidedRays.actual_own_folded_growth_forces_true_fixed_core_mass
end
end EMClassification.Tod3.SpinEnd
