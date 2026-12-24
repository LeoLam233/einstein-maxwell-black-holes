import integration_tod3.SpinActualFiniteNativeParallelFromSameEnergy
import integration_tod3.SpinActualFixedQuaternionStrongRotation
import integration_tod3.SpinActualQuaternionRelativeSign
import integration_tod3.SpinActualPhysicalHilbertStrongNativeWindow
import integration_tod3.SpinActualLimitOwnsRealParallelJet
import integration_tod3.SpinActualRestrictedSameSectionAndMass

/-! The chart windows cover the original open precompact core.
Their compact closures lie in the original ambient chart, not
necessarily inside the core itself. Test normalization uses exactly
the restricted original volume; only the same resulting strong
spinor and its parallel equation descend to the open subatlas. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinRegularization TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 22000000

variable {M I : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}

theorem ActualC30RMarkedSpinLift.actual_same_growing_open_core_retains_native_parallel_section
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (p : I→U) (a b c L : I→ℝ) (L₀ : ∀ i,0<L i)
    (closed : ∀ i,actualSpaceCubeCL.symm '' actualClosedCube (a i) (b i) (c i) (L i)⊆(A.chart (p i).val).target)
    (inside : ∀ i,A.physicalImage (p i).val
      (actualSpaceCubeCL ⁻¹' (actualOpenSpinCube (a i) (b i) (c i) (L i) : Set CubePoint))⊆U)
    (cover : ∀ x : U,∃ i,x.val∈A.physicalImage (p i).val
      (actualSpaceCubeCL ⁻¹' (actualOpenSpinCube (a i) (b i) (c i) (L i) : Set CubePoint)))
    (E : I→SpaceModel→Tangent)
    (ES : ∀ i k,ContDiffOn ℝ ∞ (fun y=>E i y k) (A.chart (p i).val).target)
    (sy : ∀ i y,y∈(A.chart (p i).val).target→∀ j k,A.metric (p i).val y j k=A.metric (p i).val y k j)
    (po : ∀ i y,y∈(A.chart (p i).val).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric (p i).val y) v)
    (Q : I→NativeSpinQuaternion) (Q₁ : ∀ i,nativeSpinQNorm (Q i)=1)
    (τ : ℕ→M→ℝ) (τS : ∀ n,ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n)) (τ₀ : ∀ n x,0<τ n x)
    (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (ψS : ∀ n,F.SmoothSection (ψ n))
    (M₀ : I→ℝ) (Mpos : ∀ i,0≤M₀ i) :
    let D := fun i=>cubeCell (a i) (b i) (c i) (L i)
    let h := fun i=>A.metric (p i).val
    let z := fun i n y=>nativeSpinQAction (nativeSpinQConj (Q i)) (F.writtenSection (ψ n) (p i).val y)
    let t := fun i n y=>τ n ((A.chart (p i).val).symm y)
    let w := fun n=>F.actualGrowingCoreRescale (A.volume.restrict U) (τ n) (ψ n)
    let q := fun i n y=>w n • normalizedSpin (actualNativeRegSpinF (z i n) (t i n) y) (z i n y)
    let R := fun i n y=>actualNativeNormalizedPlusJet (h i) (z i n) (t i n) y (E i y)
    (∀ i n,(∫ y in D i,sqSpin (q i n (actualSpaceCubeCL.symm y)) ∂cubeLebesgue)≤M₀ i) →
    (∀ i n,IntegrableOn (fun y=>∑ k : Ix3,sqSpin (R i n (actualSpaceCubeCL.symm y) k)) (D i) cubeLebesgue) →
    (∀ i,Tendsto (fun n=>∫ y in D i,∑ k : Ix3,sqSpin (R i n (actualSpaceCubeCL.symm y) k) ∂cubeLebesgue)
      atTop (𝓝 0)) →
    ∃ s : ℕ→ℕ,StrictMono s ∧
    ∃ ξ : ∀ x : U,(F.restrictOpenPhysical U Uo).PhysicalFiber x,
      let B := A.restrictOpen U Uo
      let F₀ := F.restrictOpenPhysical U Uo
      let v := F₀.markedPhysicalSpinNorm ξ
      let u := fun n=>F₀.markedPhysicalSpinNorm (F.restrictPhysicalSection U Uo
        (F.actualGrowingCoreUnitSpinor (A.volume.restrict U) (τ (s n)) (ψ (s n))))
      Continuous v ∧
      (∀ x,Nonempty (ActualParallelSpinChart (fun y=>F₀.squaredNorm (ξ y)) x)) ∧
      (∀ n,Integrable (fun x=>(u n x-v x)^2) B.volume) ∧
      Tendsto (fun n=>∫ x,(u n x-v x)^2 ∂B.volume) atTop (𝓝 0) ∧
      ∃ qLimit : I→SpaceModel→Spin,∀ i,
        let W := actualSpaceCubeCL ⁻¹' (actualOpenSpinCube (a i) (b i) (c i) (L i) : Set CubePoint)
        W⊆(B.chart (p i)).target ∧
        (∀ j,ContDiffOn ℝ ∞ (fun y=>qLimit i y j) W) ∧
        (∀ y∈W,∀ k,actualNativeSpinPartial k (qLimit i) y=
          actualNativePlusCoordinateLower (h i) y (E i y) k (qLimit i y)) ∧
        ∀ y∈W,F₀.writtenSection ξ (p i) y=nativeSpinQAction (Q i) (qLimit i y) := by
  intro D h z t w q R MM RI RL
  let O := fun i=>actualOpenSpinCube (a i) (b i) (c i) (L i)
  let W := fun i=>actualSpaceCubeCL ⁻¹' (O i : Set CubePoint)
  let C := fun i=>actualSpaceCubeCL.symm '' actualClosedCube (a i) (b i) (c i) (L i)
  have sub (i : I) : W i⊆C i := by
    intro y hy
    refine ⟨actualSpaceCubeCL y,?_,actualSpaceCubeCL.symm_apply_apply y⟩
    exact ⟨⟨⟨hy.1.1.1.le,hy.1.1.2.le⟩,⟨hy.1.2.1.le,hy.1.2.2.le⟩⟩,⟨hy.2.1.le,hy.2.2.le⟩⟩
  have Wo (i : I) : IsOpen (W i) := (O i).isOpen.preimage actualSpaceCubeCL.continuous
  have WH (i : I) : W i⊆(A.chart (p i).val).target := (sub i).trans (closed i)
  have Qc (i : I) : nativeSpinQNorm (nativeSpinQConj (Q i))=1 := by
    rw [actual_native_quaternion_conj_norm,Q₁ i]
  have zs (i : I) (n : ℕ) (j : Fin 2) :
      ContDiffOn ℝ ∞ (fun y=>z i n y j) (A.chart (p i).val).target :=
    actual_native_spin_quaternion_action_is_smooth (fun _=>nativeSpinQConj (Q i))
      (F.writtenSection (ψ n) (p i).val) contDiffOn_const (fun _=>contDiffOn_const) (ψS n (p i).val) j
  have wB (n : ℕ) : |w n|≤1 := by
    have J := F.actual_growing_core_rescale_positive_le_one (A.volume.restrict U) (τ n) (ψ n)
    rw [abs_of_pos J.1]
    exact J.2
  obtain ⟨s,sm,Z,ZS⟩ := actual_finite_native_normalized_tests_parallel_limit_from_same_plus
    a b c L L₀ (fun i=>(A.chart (p i).val).target) (fun i=>(A.chart (p i).val).open_target) closed
    h E (fun i=>A.metricSmooth (p i).val) sy po ES z t w zs (fun i n=>τS n (p i).val)
    (fun _ n y _=>τ₀ n _) wB M₀ Mpos MM RI RL
  let B := A.restrictOpen U Uo
  let F₀ := F.restrictOpenPhysical U Uo
  let μ := A.volume.restrict U
  let va := fun n=>F.actualGrowingCoreUnitSpinor μ (τ (s n)) (ψ (s n))
  let v := fun n=>F.restrictPhysicalSection U Uo (va n)
  let Zp := fun i y=>nativeSpinQAction (Q i) (Z i y)
  have WH₀ (i : I) : W i⊆(B.chart (p i)).target := by
    intro y hy
    change y∈(A.restrictOpenChart U Uo (p i)).target
    rw [A.restrictOpenChart_target U Uo]
    exact ⟨WH i hy,inside i ⟨y,hy,rfl⟩⟩
  have cover₀ (x : U) : ∃ i,x∈B.physicalImage (p i) (W i) := by
    obtain ⟨i,y,hy,hx⟩ := cover x
    refine ⟨i,y,hy,Subtype.ext ?_⟩
    exact (A.restrictOpenChart_inv_apply U Uo (p i) y (WH₀ i hy)).trans hx
  have vS (n : ℕ) : F₀.SmoothSection (v n) :=
    F.restrictPhysicalSection_smooth_same_atlas U Uo (va n)
      (F.actual_growing_same_chart_core_normalized_test_smooth μ (τ (s n)) (ψ (s n))
        (τS (s n)) (τ₀ (s n)) (ψS (s n)))
  have SZp (i : I) (k : Fin 2) : ContDiffOn ℝ ∞ (fun y=>Zp i y k) (W i) :=
    actual_native_spin_quaternion_action_is_smooth (fun _=>Q i) (Z i)
      contDiffOn_const (fun _=>contDiffOn_const) (ZS i).1 k
  have read (i : I) (n : ℕ) (y : SpaceModel) (hy : y∈W i) :
      nativeSpinQAction (Q i) (q i (s n) y)=F₀.writtenSection (v n) (p i) y := by
    have J := F.actual_growing_unit_spinor_true_native_marked_read μ (τ (s n)) (ψ (s n))
      (p i).val y (WH i hy) (nativeSpinQConj (Q i)) (Qc i)
    change nativeSpinQAction (nativeSpinQConj (Q i)) (F.writtenSection (va n) (p i).val y)=q i (s n) y at J
    rw [show F₀.writtenSection (v n) (p i) y=F.writtenSection (va n) (p i).val y from
      F.restrictPhysicalSection_written_same_native_spinor U Uo (va n) (p i) y (WH₀ i hy),←J]
    exact (actual_c30r_spin_quaternion_inverse_action (Q i) (Q₁ i) _).1
  have SI (i : I) :
      (∀ n k,IntegrableOn (fun y=>(readSpinRealSlot (F₀.writtenSection (v n) (p i) y) k-
        readSpinRealSlot (Zp i y) k)^2) (W i) volume) ∧
      (∀ k,Tendsto (fun n=>∫ y in W i,(readSpinRealSlot (F₀.writtenSection (v n) (p i) y) k-
        readSpinRealSlot (Zp i y) k)^2) atTop (𝓝 0)) := by
    let μ := (volume : Measure SpaceModel).restrict (W i)
    let d := fun n k y=>(readSpinRealSlot (F₀.writtenSection (v n) (p i) y) k-
        readSpinRealSlot (Zp i y) k)^2
    let f := fun n k y=>(readSpinRealSlot (nativeSpinQAction (Q i) (q i (s n) y)) k-
        readSpinRealSlot (nativeSpinQAction (Q i) (Z i y)) k)^2
    have eq (n : ℕ) (k : SpinRealSlot) : d n k=ᵐ[μ]f n k :=
      (ae_restrict_mem (Wo i).measurableSet).mono fun y hy=>by dsimp [d,f,Zp]; rw [read i n y hy]
    have SP (n : ℕ) (k : SpinRealSlot) : ContinuousOn (d n k) (W i) := by
      rcases k with ⟨j,r⟩
      have Uc := (vS n (p i) j).continuousOn.mono (WH₀ i)
      have Zc := (SZp i j).continuousOn
      cases r
      · exact ((Complex.continuous_re.comp_continuousOn Uc).sub
          (Complex.continuous_re.comp_continuousOn Zc)).pow 2
      · exact ((Complex.continuous_im.comp_continuousOn Uc).sub
          (Complex.continuous_im.comp_continuousOn Zc)).pow 2
    obtain ⟨I',L'⟩ := actual_native_four_slots_strong_after_one_unit_spin_rotation μ (Q i) (Q₁ i)
      (fun n=>q i (s n)) (Z i) (ZS i).2.2.1 (ZS i).2.2.2
      (fun n k=>((SP n k).aestronglyMeasurable (Wo i).measurableSet).congr (eq n k))
    exact ⟨fun n k=>(I' n k).congr (eq n k).symm,
      fun k=>(L' k).congr' (Eventually.of_forall fun n=>integral_congr_ae (eq n k).symm)⟩
  have HI (i : I) :
      let Y := B.physicalImage (p i) (W i)
      let e := fun n x=>‖actualSpinHilbertOf (F₀.writtenSection (v n) (p i) (B.chart (p i) x))-
        actualSpinHilbertOf (Zp i (B.chart (p i) x))‖^2
      (∀ n,IntegrableOn (e n) Y B.volume) ∧
      Tendsto (fun n=>∫ x in Y,e n x ∂B.volume) atTop (𝓝 0) := by
    have Kc : IsCompact (C i) := (actual_closed_cartesian_cube_compact _ _ _ _).image actualSpaceCubeCL.symm.continuous
    obtain ⟨Db,_,DB⟩ := actual_finite_local_chart_families_uniformly_bounded_on_compact
      (fun _ : Fin 1=>actualHorizontalChartDensity (A.metric (p i).val)) Kc
      (fun _=> (A.chartDensity_continuousOn (p i).val).mono (closed i))
    exact actual_true_four_native_slots_strong_return_to_same_atlas_Hilbert F₀ (p i) (W i) (Wo i) (WH₀ i)
      Db (fun y hy=>(le_abs_self _).trans (DB 0 y (sub i hy))) v vS (Zp i) (SZp i) (SI i).1 (SI i).2
  obtain ⟨ξ,ξr,cont,Is,Sl⟩ := F₀.actual_finite_native_strong_limits_glue_one_physical_section
    p W Wo WH₀ cover₀ v vS Zp SZp (fun n i=>(HI i).1 n) (fun i=>(HI i).2)
  refine ⟨s,sm,ξ,cont,?_,Is,Sl,Z,fun i=>⟨WH₀ i,(ZS i).1,fun y hy k=>(ZS i).2.1 k y hy,ξr i⟩⟩
  intro x
  obtain ⟨i,xi⟩ := cover₀ x
  have source := B.physicalImage_subset_source (p i) (WH₀ i) xi
  have tar : B.chart (p i) x∈W i := by
    obtain ⟨y,hy,hyx⟩ := xi
    rw [←hyx,(B.chart (p i)).right_inv (WH₀ i hy)]
    exact hy
  exact F₀.actual_physical_limit_owns_local_parallel_jet ξ (p i) x (O i) (E i) (Z i) (Q i) (Q₁ i)
    (h i) rfl (W i) rfl (WH₀ i) source tar (ZS i).1 (fun j=>(ES i j).mono (WH i))
    (fun y hy=>sy i y (WH i hy)) (fun y hy=>po i y (WH i hy)) (ξr i) (fun y hy k=>(ZS i).2.1 k y hy)

#print axioms ActualC30RMarkedSpinLift.actual_same_growing_open_core_retains_native_parallel_section
end
end EMClassification.Tod3.SpinClifford