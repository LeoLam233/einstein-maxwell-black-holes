import integration_tod3.SpinActualTheOriginalUnreflectedPhysicalBulkPaysTheNormalizedDiracDerivativeInEveryTrueNativeChart

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinRegularization
  RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17200000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  {A : ActualSpatialMetricAtlas M}

theorem actual_spin_one_and_the_same_true_unreflected_Maxwell_and_Dirac_account_generates_every_original_local_estimate_on_the_complete_curved_atlas
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (t R : M→ℝ) (Rc : Continuous R) (E Z : RestActualSpatialDivergenceField A)
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (ts : restActualSpatialWrittenSmooth A t)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (mark : ∀p y,y∈(A.chart p).target→F.coframe p=ᶠ[𝓝 y] fun z=>actualPhysicalOrientedSpinCoframe (G.sigma p) (A.metric p z))
    (curv : ∀p y,y∈(A.chart p).target→R ((A.chart p).symm y)=actualNativeFullScalarCurvature (A.metric p) y)
    (conn:IsPreconnected (univ:Set M)) (shell:Set M) (compact:IsCompact shell)
    (wc:Continuous (fun x=>defectWeight (G.S x) 1)) (dc:Continuous (fun x=>defectQuadratic (G.S x)))
    (V : ℝ) (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}
      ≤ENNReal.ofReal V)
    (τ : ℕ→M→ℝ) (τS : ∀ n,ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n))
    (τC : ∀ n,Continuous (τ n)) (τ₀ : ∀ n x,0<τ n x)
    (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (Ψ : ∀ n,F.SmoothSection (ψ n)) :
    let v := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
    let src := fun n=>F.markedSameSpinBookSource (τ n) R (ψ n)
    let J := fun n=>F.markedSpinEnergyDivergenceField (τ n) (ψ n) (τS n) (τ₀ n) (Ψ n) sm sym
    let K := actualZeroSpatialDivergenceField A
    let W := fun n=>actualPairedWrittenPhysicalSwitch (v n) (fun _=>0) t
      (F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n) (τS n) (τ₀ n) (Ψ n)).1
      (fun _=>contDiffOn_const) ts E Z sym tr
    let P := fun n=>actualPhysicalPairedBulk (W n) (J n) K (src n)
    (∀ n,Integrable (src n) A.volume) →
    Tendsto (fun n=>∫ x,|src n x| ∂A.volume) atTop (𝓝 0) →
    (∀ n i,Tendsto (fun x=>actualPhysicalPairedCutoffBoundary (W n) (J n) K D.height x)
      (D.markedEndFilter i) (𝓝 0)) →
    (∃γ>0,∀ᶠ n in atTop,γ≤F.actualGrowingCoreUnscaledL2 (A.volume.restrict shell) (τ n) (ψ n)) →
    ∃W:ActualOneOriginalGrowingDiracSequence F,W.ψ=ψ ∧ W.τ=τ ∧ W.price=P ∧
      ∀x,Nonempty (ActualOneOriginalDiracSequenceCoreAt F W G.S (actualPhysicalTransportNativeEPlus E Z) x) := by
  intro v src J K W P si sl rim anchor
  let coeff:=actualPhysicalTransportNativeEPlus E Z
  have origin (x:M):F.coframe x=ᶠ[𝓝 (A.chart x x)] fun y=>actualPhysicalOrientedSpinCoframe (G.sigma x) (A.metric x y):=mark x _ ((A.chart x).map_source (A.memSource x))
  obtain ⟨pi,paid,_,limit⟩:=D.actual_unreflected_growing_one_source_produces_true_book_budget F compatible t R Rc E Z G ts sym pos tr sm origin V endVol τ τS τC τ₀ ψ Ψ si sl rim
  let B:ActualOneOriginalGrowingDiracSequence F:=⟨τ,τS,τ₀,ψ,Ψ,P,fun n=>(pi n).1⟩
  refine ⟨B,rfl,rfl,rfl,?_⟩
  obtain ⟨γ,gp,mass⟩:=anchor
  let Q:=fun p=>actualSpinSignQuaternion (G.sigma p)
  let X:M→SpaceModel→Tangent:=fun _ _=>0
  let phase:M→SpaceModel→ℝ:=fun _ _=>0
  have coeffEq (p:M) (y:SpaceModel):actualOriginalCorePairedFluxElectric (A:=A) G.S coeff p (X p) (phase p) y=coeff p y:=
    actual_spin_reading_EPlus_with_zero_auxiliary_shift_and_phase_is_the_original_electric_input _ _
  have rows (p:M) (y:SpaceModel) (hy:y∈(A.chart p).target) (i j:Ix3):A.metric p y i j=A.metric p y j i:=congrFun (congrFun (sym p y hy) j) i
  have coef (p:M) (i:Ix3):ContDiffOn ℝ ∞ (fun y=>actualOriginalCorePairedFluxElectric (A:=A) G.S coeff p (X p) (phase p) y i) (A.chart p).target:=by
    apply (actual_spin_the_native_paired_electric_coefficient_of_the_two_true_divergence_fields_is_smooth_in_every_spatial_chart E Z p (rows p) (pos p) i).congr
    exact fun y _=>congrArg (fun w:Tangent=>w i) (coeffEq p y)
  have energy (p:M) (n:ℕ) (y:SpaceModel) (hy:y∈(A.chart p).target):
      actualOneOriginalPhysicalGrowingJetPrice F B G.S coeff X phase Q p n y≤226*B.price n ((A.chart p).symm y):=by
    have cost:=actual_spin_the_same_one_sided_physical_bulk_bounds_the_true_normalized_Dirac_derivative_in_every_chart_of_the_unaltered_metric F t R E Z G (τ n) (ψ n) ts (τS n) (τ₀ n) (Ψ n) sym pos tr sm mark curv p y hy
    unfold actualOneOriginalPhysicalGrowingJetPrice
    rw [coeffEq]
    exact cost
  exact actual_spin_one_positive_mass_on_one_fixed_original_shell_and_one_global_integral_account_produce_all_necessary_spatial_Dirac_core_estimates F B G.S coeff X phase Q
    (fun p=>(actual_spin_sign_quaternion_reads_oriented_rotation _ (G.sign p)).1) coef conn shell compact γ gp mass
    (fun n x=>(paid n x).1.trans (paid n x).2.1) (fun n=>(pi n).2) limit _ wc dc (fun n x=>(paid n x).2.2) 226 (by norm_num) energy

#print axioms actual_spin_one_and_the_same_true_unreflected_Maxwell_and_Dirac_account_generates_every_original_local_estimate_on_the_complete_curved_atlas
end
end EMClassification.Tod3.SpinEnd