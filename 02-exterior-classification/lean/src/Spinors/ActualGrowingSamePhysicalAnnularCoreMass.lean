import integration_tod3.SpinActualGrowingRegularizerGap
import integration_tod3.SpinActualCoreOneAnnulusMeasure
import integration_tod3.SpinActualOneSidedTailPhysicalSourcePrice

/-! Nonvanishing of the actual growing spinor on a single connected
compact core. The original outgoing trace fixes an absolute mass on
one annulus even as the compact correction supports escape. The
regularizer and the normalized spinor here are from the same ψₙ. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization
open scoped Topology ContDiff BigOperators NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualMarkedOneSidedRays.actual_growing_same_Book_spinor_has_positive_unscaled_core_mass
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ] [IsFiniteMeasure μ]
    {D : ActualSpinEndHeightCover M I} {W : Set M} {E : M→SpaceModel→Tangent}
    (C : ActualMarkedOneSidedRays (A:=A) D W E Y μ)
    (Wm : MeasurableSet W) (U : Set M) (Um : MeasurableSet U)
    (ann : ∀ a t,t∈Ioc C.s₀ (C.s₀+1)→C.map (a,t)∈U)
    (F : ActualC30RMarkedSpinLift A) (ψ : ℕ→(∀ x,F.PhysicalFiber x))
    (τ : ℕ→M→ℝ) (τ₀ : ∀ n x,0<τ n x)
    (ε : ℕ→ℝ) (τU : ∀ n x,x∈U→τ n x≤ε n)
    (εL : Tendsto ε atTop (𝓝 0))
    (E₀ : ℝ) (Edev : ∀ a,IntegrableOn (fun t=>C.electric a t-1) (Ici C.s₀))
    (Eprice : ∀ a,(∫ t in Ici C.s₀,|C.electric a t-1|)≤E₀)
    (g : ℕ→M→ℝ) (g₀ : ∀ n x,x∈W→0≤g n x)
    (gI : ∀ n,IntegrableOn (g n) W A.volume)
    (gL : Tendsto (fun n=>∫ x in W,g n x ∂A.volume) atTop (𝓝 0))
    (dv : ℕ→Y→ℝ→ℝ) (K : ℝ) (K₀ : 0≤K) :
    let v := fun n x=>F.markedPhysicalSpinRegularizer (τ n) (ψ n) x
    let q := fun n x=>F.actualGrowingCoreAmplitude (τ n) (ψ n) x
    let ρ := fun n (z : Y×ℝ)=>2*dv n z.1 z.2-v n (C.map z)*C.electric z.1 z.2
    (∀ n,IntegrableOn (fun x=>(v n x)^2) U A.volume) →
    (∀ n,IntegrableOn (fun x=>(q n x)^2) U A.volume) →
    (∀ n a,ContinuousOn (dv n a) (Ici C.s₀)) →
    (∀ n a t,t∈Ici C.s₀→HasDerivAt (fun s=>v n (C.map (a,s))) (dv n a t) t) →
    (∀ n a,Tendsto (fun t=>v n (C.map (a,t))/spinRayIntegratingFactor C.s₀ (C.electric a) t)
      atTop (𝓝 ((cylindricalB₀ C.s₀ (C.electric a))⁻¹))) →
    (∀ n,AEStronglyMeasurable (fun z=>(ρ n z)^2) (μ.prod (volume.restrict (Ici C.s₀)))) →
    (∀ n a t,t∈Ici C.s₀→(ρ n (a,t))^2≤K*g n (C.map (a,t))) →
    ∃ γ : ℝ,0<γ ∧ ∀ᶠ n in atTop,
      γ≤F.actualGrowingCoreUnscaledL2 (A.volume.restrict U) (τ n) (ψ n) := by
  intro v q ρ VI QI dC dEv lim rM point
  let ν := μ.prod (volume.restrict (Ioc C.s₀ (C.s₀+1)))
  let ν' := μ.prod (volume.restrict (Ioi C.s₀))
  let b := (ENNReal.ofReal C.volumeConstant).toReal
  let H := Real.exp (C.s₀-2*E₀)*μ.real univ
  have H₀ : 0<H := mul_pos (Real.exp_pos _) (ENNReal.toReal_pos C.angular_nonzero (measure_ne_top μ univ))
  have b₀ : 0≤b := ENNReal.toReal_nonneg
  let c := 1+b
  have c₀ : 0<c := by unfold c; positivity
  let B := Real.exp (2*E₀)/2
  have B₀ : 0≤B := by unfold B; positivity
  have w : (volume : Measure ℝ) (Ioc C.s₀ (C.s₀+1))=1 := by simp [Real.volume_Ioc]
  let _ : IsFiniteMeasure (volume.restrict (Ioc C.s₀ (C.s₀+1))) :=
    ⟨by rw [Measure.restrict_apply_univ,w]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (μ.prod (volume.restrict (Ioc C.s₀ (C.s₀+1)))))
  have m0 (n : ℕ) := C.true_annulus_integrable_over_one_physical_core μ U Um ann (fun x=>(v n x)^2) (fun _ _=>sq_nonneg _) (VI n)
  have q0 (n : ℕ) := C.true_annulus_integrable_over_one_physical_core μ U Um ann (fun x=>(q n x)^2) (fun _ _=>sq_nonneg _) (QI n)
  have r0 (n : ℕ) := C.true_radial_square_paid_by_original_open_half μ Wm (g n) (g₀ n) (gI n)
    (ρ n) K K₀ (rM n) (point n)
  have νMass : ν.real univ=μ.real univ := actual_same_annulus_product_mass μ C.s₀
  have aEq (n : ℕ) :
      (∫ z,(v n (C.map z))^2 ∂ν)≤
        (∫ z,(q n (C.map z))^2 ∂ν)+ε n*μ.real univ := by
    have pointGap : ∀ᵐ z ∂ν,(v n (C.map z))^2≤(q n (C.map z))^2+ε n := by
      filter_upwards [(Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.preimage measurable_snd)).2
        (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioc)] with z hz
      have e := (F.actual_growing_regularizer_gap_same_physical_amplitude (τ n) (ψ n)
        (C.map z) (τ₀ n _)).2.2.trans (τU n _ (ann z.1 z.2 hz))
      linarith only [e]
    have J := integral_mono_ae (m0 n).1 ((q0 n).1.add (integrable_const (ε n))) pointGap
    change (∫ z,(v n (C.map z))^2 ∂ν)≤∫ z,(q n (C.map z))^2+ε n ∂ν at J
    have addInt := integral_add (μ:=ν)
      (show Integrable (fun z=>(q n (C.map z))^2) ν from (q0 n).1)
      (show Integrable (fun _ : Y×ℝ=>ε n) ν from integrable_const _)
    rw [addInt,integral_const,smul_eq_mul,νMass,mul_comm (μ.real univ)] at J
    exact J
  have absolute (n : ℕ) :
      H≤2*c*(∫ x in U,(q n x)^2 ∂A.volume)+
        (2*ε n*μ.real univ+B*(K*b)*(∫ x in W,g n x ∂A.volume)) := by
    have G := actual_growing_annulus_lower_from_one_physical_tail_only μ C.s₀ E₀ C.electric
      (fun a t=>v n (C.map (a,t))) (dv n) C.electricContinuous Edev Eprice
      (dC n) (dEv n) (lim n) (m0 n).1 (r0 n).1
    change H≤2*(∫ z,(v n (C.map z))^2 ∂ν)+B*(∫ z,(ρ n z)^2 ∂ν') at G
    have Q := (aEq n).trans (add_le_add (q0 n).2 (le_refl _))
    have D := mul_le_mul_of_nonneg_left (r0 n).2 B₀
    have X : 0≤∫ x in U,(q n x)^2 ∂A.volume := integral_nonneg fun _=>sq_nonneg _
    have Y := mul_le_mul_of_nonneg_right (show b≤c by dsimp [c]; linarith) X
    change (∫ z,(v n (C.map z))^2 ∂ν)≤b*(∫ x in U,(q n x)^2 ∂A.volume)+ε n*μ.real univ at Q
    change B*(∫ z,(ρ n z)^2 ∂ν')≤B*(K*b*(∫ x in W,g n x ∂A.volume)) at D
    linarith only [G,Q,D,Y]
  have rest : Tendsto (fun n=>2*ε n*μ.real univ+B*(K*b)*(∫ x in W,g n x ∂A.volume))
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,add_zero] using (((εL.const_mul 2).mul_const (μ.real univ)).add
      (gL.const_mul (B*(K*b))))
  let γ := Real.sqrt (H/(4*c))
  have γ0 : 0<γ := Real.sqrt_pos.mpr (div_pos H₀ (by positivity))
  refine ⟨γ,γ0,?_⟩
  filter_upwards [rest.eventually_le_const (show 0<H/2 by positivity)] with n hn
  change Real.sqrt (H/(4*c))≤Real.sqrt (∫ x in U,(q n x)^2 ∂A.volume)
  apply Real.sqrt_le_sqrt
  have L := absolute n
  exact (div_le_iff₀ (by positivity : 0<4*c)).2 (by linarith only [L,hn])

#print axioms ActualMarkedOneSidedRays.actual_growing_same_Book_spinor_has_positive_unscaled_core_mass
end
end EMClassification.Tod3.SpinEnd
