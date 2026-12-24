import integration_tod3.SpinActualOpenCoreOwnBookCubeInputs
import integration_tod3.SpinActualOpenCoreRetainsNativeParallelSection
import integration_tod3.SpinActualNativeExactElectricParallelFlat
import integration_tod3.SpinActualOpenCoreSameNormalizedSection
import integration_tod3.SpinActualSameFiniteCorePhysicalRigidity
import integration_tod3.SpinActualCoreNormalizedDefectPaidBySameBook

/-! C30R compact-core conclusion on the original open physical
half: its genuine book controls the real native sequence, and its
own fixed outer mass excludes the zero parallel solution. Both
Maxwell and geometric coefficients are the original core fields. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinRegularization SpinEnd
  PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 24500000

variable {M I : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}

theorem ActualC30RMarkedSpinLift.actual_open_core_same_original_book_geometric_and_conformal_rigidity
    (F : ActualC30RMarkedSpinLift A)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] [PreconnectedSpace U] (Uc : IsCompact (closure U))
    (p : I→U) (a b c L : I→ℝ) (L₀ : ∀ i,0<L i)
    (closed : ∀ i,actualSpaceCubeCL.symm '' actualClosedCube (a i) (b i) (c i) (L i)⊆(A.chart (p i).val).target)
    (inside : ∀ i,A.physicalImage (p i).val (actualSpaceCubeCL ⁻¹' actualOpenCube (a i) (b i) (c i) (L i))⊆U)
    (cover : ∀ x : U,∃ i,x.val∈A.physicalImage (p i).val (actualSpaceCubeCL ⁻¹' actualOpenCube (a i) (b i) (c i) (L i)))
    (E : I→SpaceModel→Tangent)
    (ES : ∀ i k,ContDiffOn ℝ ∞ (fun y=>E i y k) (A.chart (p i).val).target)
    (sy : ∀ i y,y∈(A.chart (p i).val).target→∀ j k,A.metric (p i).val y j k=A.metric (p i).val y k j)
    (po : ∀ i y,y∈(A.chart (p i).val).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric (p i).val y) v)
    (Q : I→NativeSpinQuaternion) (Q₁ : ∀ i,nativeSpinQNorm (Q i)=1)
    (τ : ℕ→M→ℝ) (τS : ∀ n,ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n)) (τ₀ : ∀ n x,0<τ n x)
    (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (ψS : ∀ n,F.SmoothSection (ψ n))
    (P : ℕ→M→ℝ) (Pm : ∀ n,Measurable (P n)) (P₀ : ∀ n x,x∈U→0≤P n x)
    (PI : ∀ n,IntegrableOn (P n) U A.volume)
    (PL : Tendsto (fun n=>∫ x in U,P n x ∂A.volume) atTop (𝓝 0))
    (K : ℝ) (K₀ : 0≤K)
    (S : M→ActualPairSlot) (Sc : ContinuousOn (fun x=>defectQuadratic (S x)) U)
    (K' : ℝ) (K'₀ : 0≤K')
    (defect : ∀ n x,x∈U→(F.markedPhysicalSpinRegularizer (τ n) (ψ n) x)^2*
      defectQuadratic (S x)≤K'*P n x)
    (γ : ℝ) (γ₀ : 0<γ)
    (mass : ∀ᶠ n in atTop,γ≤F.actualGrowingCoreUnscaledL2 (A.volume.restrict U) (τ n) (ψ n)) :
    let z := fun i n y=>nativeSpinQAction (nativeSpinQConj (Q i)) (F.writtenSection (ψ n) (p i).val y)
    let t := fun i n y=>τ n ((A.chart (p i).val).symm y)
    let R := fun i n y=>actualNativeNormalizedPlusJet (A.metric (p i).val) (z i n) (t i n) y (E i y)
    (∀ i n y,actualSpaceCubeCL y∈actualOpenCube (a i) (b i) (c i) (L i)→
      (∑ k : Ix3,sqSpin (R i n y k))≤K*P n ((A.chart (p i).val).symm y)) →
    (∀ x∈U,(S x).K₂=0 ∧ (S x).E₁=0 ∧ (S x).B₁=0 ∧ (S x).c=0 ∧ (S x).magnetic=0) ∧
    ∀ i (Ω : Set SpaceModel),IsOpen Ω→
      Ω⊆actualSpaceCubeCL ⁻¹' actualOpenCube (a i) (b i) (c i) (L i)→
      ∀ (ℓ : SpaceModel→ℝ) (El X : SpaceModel→Tangent) (d : SpaceModel→ℝ),
        let h := A.metric (p i).val
        ContDiffOn ℝ ∞ ℓ Ω→EqOn El (actualNativeFrameD h ℓ) Ω→
        (∀ y∈Ω,E i y=EPlus (S ((A.chart (p i).val).symm y)) (El y) (X y) (d y))→
        ∀ y∈Ω,∀ j k,actualNativeOriginalRiemannMatrix
          (nativeSpinConformalMetric h (fun v=>Real.exp (ℓ v))) j k y=0 := by
  intro z t R plus
  let B := A.restrictOpen U Uo
  let F₀ := F.restrictOpenPhysical U Uo
  let μ := A.volume.restrict U
  let v := fun n=>F.actualGrowingCoreUnitSpinor μ (τ n) (ψ n)
  let w := fun n=>F.markedPhysicalSpinNorm (v n)
  let τ' := fun n=>τ n ∘ (Subtype.val : U→M)
  let ψ' := fun n=>F.restrictPhysicalSection U Uo (ψ n)
  let v' := fun n=>F₀.actualGrowingCoreUnitSpinor B.volume (τ' n) (ψ' n)
  let w' := fun n=>F₀.markedPhysicalSpinNorm (v' n)
  let S' := fun x : U=>S x.val
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have MP := A.actual_open_subatlas_volume_is_restriction_of_same_physical_volume U Uo
  let _ : IsFiniteMeasure B.volume := ⟨by
    have L := congrArg (fun ν : Measure M=>ν univ) MP.map_eq
    rw [Measure.map_apply MP.measurable MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at L
    exact L.trans_lt ((measure_mono subset_closure).trans_lt (Uc.measure_lt_top))⟩
  have vS (n : ℕ) : F.SmoothSection (v n) :=
    F.actual_growing_same_chart_core_normalized_test_smooth μ (τ n) (ψ n) (τS n) (τ₀ n) (ψS n)
  have vC (n : ℕ) : Continuous (fun x=>F.squaredNorm (v n x)) :=
    F.physical_squaredNorm_continuous_from_native_tests (v n) (fun p j=>(vS n p j).continuousOn)
  have mI (n : ℕ) : IntegrableOn (fun x=>F.squaredNorm (v n x)) U A.volume :=
    ((vC n).continuousOn.integrableOn_compact Uc).mono_set subset_closure
  have wC (n : ℕ) : Continuous (w n) := Real.continuous_sqrt.comp (vC n)
  have wEq (n : ℕ) (x : M) : (w n x)^2=F.squaredNorm (v n x) :=
    Real.sq_sqrt (F.actual_marked_squaredNorm_nonnegative _)
  have unC (n : ℕ) : Continuous (F.actualGrowingCoreAmplitude (τ n) (ψ n)) := by
    have Z := F.actual_marked_normalized_spinor_smooth (τ n) (ψ n) (τS n) (τ₀ n) (ψS n)
    exact Real.continuous_sqrt.comp (F.physical_squaredNorm_continuous_from_native_tests _
      (fun p j=>(Z p j).continuousOn))
  have uns (n : ℕ) : AEStronglyMeasurable (fun x=>(F.actualGrowingCoreAmplitude (τ n) (ψ n) x)^2) μ :=
    ((unC n).pow 2).aestronglyMeasurable
  have vread (n : ℕ) : F.restrictPhysicalSection U Uo (v n)=v' n :=
    F.restrictPhysicalSection_same_normalized_growing_test U Uo (τ n) (ψ n) (uns n)
  have wread (n : ℕ) (x : U) : w' n x=w n x.val := by
    change F₀.markedPhysicalSpinNorm (v' n) x=Real.sqrt (F.squaredNorm (v n x.val))
    rw [←vread n,markedPhysicalSpinNorm,F.restrictPhysicalSection_same_squared_pointwise_norm U Uo (v n) x]
  have md (n : ℕ) :
      F₀.actualGrowingCoreUnscaledL2 B.volume (τ' n) (ψ' n)=
        F.actualGrowingCoreUnscaledL2 μ (τ n) (ψ n) :=
    F.restrictPhysicalSection_same_growing_core_L2_mass U Uo (τ n) (ψ n) (uns n)
  have cube (i : I) := F.actual_same_book_on_open_core_supplies_ambient_full_cube_inputs
    (p i).val (a i) (b i) (c i) (L i) (closed i) U Uo.measurableSet (inside i) (E i) (ES i)
    (sy i) (po i) (Q i) (Q₁ i) τ τS τ₀ ψ ψS P Pm P₀ PI PL K K₀ mI (plus i)
  choose C C₀ CM CI CL using cube
  obtain ⟨s,ss,ξ,ΞC,ΞP,ΞI,ΞL,qLimit,qNative⟩ := F.actual_same_growing_open_core_retains_native_parallel_section
    U Uo p a b c L L₀ closed inside cover E ES sy po Q Q₁ τ τS τ₀ ψ ψS C C₀ CM CI CL
  let G := fun n x=>defectQuadratic (S x)*(w n x)^2
  have GM (n : ℕ) : AEStronglyMeasurable (G n) μ :=
    (Sc.mul (((wC n).pow 2).continuousOn)).aestronglyMeasurable Uo.measurableSet
  obtain ⟨GI,gLim⟩ := F.actual_same_original_folded_geometric_defect_pays_core_normalized_spinor A.volume U
    Uo.measurableSet τ ψ τ₀ S P K' K'₀ PI P₀ PL defect GM
  have wc' (n : ℕ) : Continuous (w' n) := by
    have e : w' n=w n ∘ (Subtype.val : U→M) := funext (wread n)
    rw [e]
    exact (wC n).comp continuous_subtype_val
  have wi' (n : ℕ) : Integrable (fun x=>(w' n x)^2) B.volume := by
    have L := MP.integrable_comp_of_integrable (mI n)
    convert L using 1
    funext x
    exact (congrArg (fun b : ℝ=>b^2) (wread n x)).trans (wEq n x.val)
  have Di' (n : ℕ) : Integrable (fun x=>defectQuadratic (S' x)*(w' n x)^2) B.volume := by
    have L := MP.integrable_comp_of_integrable (GI n)
    simpa only [G,Function.comp_def,S',wread] using L
  have E (n : ℕ) :
      (∫ x,defectQuadratic (S' x)*(w' n x)^2 ∂B.volume)=∫ x in U,G n x ∂A.volume := by
    have T := integral_map MP.measurable.aemeasurable
      (show AEStronglyMeasurable (G n) (Measure.map Subtype.val B.volume) from MP.map_eq.symm ▸ (GI n).aestronglyMeasurable)
    rw [MP.map_eq] at T
    exact (by simpa only [Function.comp_def,G,S',wread] using T.symm)
  have DL' : Tendsto (fun n=>∫ x,defectQuadratic (S' x)*(w' n x)^2 ∂B.volume) atTop (𝓝 0) :=
    gLim.congr' (Eventually.of_forall fun n=>(E n).symm)
  have Sc' : Continuous (fun x : U=>defectQuadratic (S' x)) := continuousOn_iff_continuous_domRestrict.mp Sc
  have normShift (n : ℕ) : F₀.markedPhysicalSpinNorm (F.restrictPhysicalSection U Uo (v n))=w' n :=
    congrArg F₀.markedPhysicalSpinNorm (vread n)
  have eqΞ (n : ℕ) :
      (fun x=>(F₀.markedPhysicalSpinNorm (F.restrictPhysicalSection U Uo (v (s n))) x-
        F₀.markedPhysicalSpinNorm ξ x)^2)=(fun x=>(w' (s n) x-F₀.markedPhysicalSpinNorm ξ x)^2) := by
    rw [normShift (s n)]
  have ΞI' (n : ℕ) : Integrable (fun x=>(w' (s n) x-F₀.markedPhysicalSpinNorm ξ x)^2) B.volume :=
    (eqΞ n) ▸ (ΞI n)
  have ΞL' : Tendsto (fun n=>∫ x,(w' (s n) x-F₀.markedPhysicalSpinNorm ξ x)^2 ∂B.volume) atTop (𝓝 0) :=
    ΞL.congr' (Eventually.of_forall fun n=>congrArg (fun f : U→ℝ=>∫ x,f x ∂B.volume) (eqΞ n))
  have large : ∀ᶠ n in atTop,γ≤F₀.actualGrowingCoreUnscaledL2 B.volume (τ' (s n)) (ψ' (s n)) :=
    (ss.tendsto_atTop.eventually mass).mono (fun n hn=>by rw [md]; exact hn)
  have T := F₀.actual_original_finite_core_same_parallel_limit_erases_geometric_defects S' Sc'
    (τ' ∘ s) (ψ' ∘ s) ξ ΞC ΞP γ γ₀ large (fun n=>(wc' (s n)).aestronglyMeasurable)
    (fun n=>wi' (s n)) ΞI' ΞL' (fun n=>Di' (s n)) (DL'.comp ss.tendsto_atTop)
  refine ⟨fun x hx=>T.2 ⟨x,hx⟩,?_⟩
  intro i Ω Ωo ΩW ℓ El X d h UC ue eplus y hy j k
  have inT (v : SpaceModel) (hv : v∈Ω) : v∈(A.chart (p i).val).target := by
    have R := (qNative i).1 (ΩW hv)
    change v∈(A.restrictOpenChart U Uo (p i)).target at R
    rw [A.restrictOpenChart_target U Uo] at R
    exact R.1
  have co (v : SpaceModel) (hv : v∈Ω) : (S ((A.chart (p i).val).symm v)).c=0 := by
    have xU := inside i ⟨v,ΩW hv,rfl⟩
    exact (T.2 ⟨(A.chart (p i).val).symm v,xU⟩).2.2.2.1
  have nz : qLimit i y≠0 := by
    have Y := F₀.squaredNorm_writtenSection ξ (p i) y ((qNative i).1 (ΩW hy))
    rw [(qNative i).2.2.2 y (ΩW hy),actual_c30r_spin_quaternion_norm,Q₁,one_mul] at Y
    have pos := T.1 ((B.chart (p i)).symm y)
    change 0<Real.sqrt (F₀.squaredNorm (ξ ((B.chart (p i)).symm y))) at pos
    intro z
    rw [Y,z] at pos
    simp [sqSpin,hRe] at pos
  exact actual_native_open_allowed_parallel_limit_where_same_E_is_exact_flattens_metric Ω Ωo h ℓ
    (fun a b=>(A.metricSmooth (p i).val a b).mono (fun v hv=>inT v hv)) UC
    (fun v hv=>sy i v (inT v hv)) (fun v hv=>po i v (inT v hv))
    (fun v=>S ((A.chart (p i).val).symm v)) El X d co ue (qLimit i)
    (fun a=>((qNative i).2.1 a).mono ΩW)
    (fun v hv k=>by rw [←eplus v hv]; exact (qNative i).2.2.1 v (ΩW hv) k)
    y hy nz j k

#print axioms ActualC30RMarkedSpinLift.actual_open_core_same_original_book_geometric_and_conformal_rigidity
end
end EMClassification.Tod3.SpinClifford
