import integration_tod3.RestActualInnerUnifiedGeometry
import integration_tod3.RestActualOuterSameADMDeepWindow
import integration_tod3.RestActualMassSameGraphCaccioppoliClosure
import integration_tod3.RestActualOriginalGraphNativeADMBook
import integration_tod3.RestActualNativeADMBookExcludesZeroEnds
import DOC_ACTUAL_EXTERIOR_BASE_CHARTED
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2

/-! A real finite physical end decomposition deletes open deep tails.
The topology is the compact closed remainder, not the open complement
of the closed tails. Closed deep bands and the original choice of
cutoffs stay in place (and still give vanishing at weak depth
inequalities). Thus the same original Jacobi superlevels, Stokes,
positive mass, nonempty physical end family and charge units are proved
directly with the physically achievable compactness condition.
No theorem with the impossible legacy core is used. -/

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Metric MeasureTheory Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
variable {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}

theorem rest_mass_actual_lapse_superlevels_from_the_closed_remainder_of_the_true_open_deep_tails
    {I : Type*} (A : ActualSpatialMetricAtlas Y) (p : Y) (R : ℝ)
    (P : I→RestMassActualEscapingCollar A) (N : Y→ℝ) (Nc : Continuous N)
    (out : ∀ ε>0,∃ r>R,∀ x∈(A.chart p).source,r≤‖A.chart p x‖→ |N x-1|≤ε)
    (inside : ∀ i,(P i).UniformZeroLapse N)
    (core : ∀ r>R,∀ b : I→ℝ,(∀ i,(P i).base≤b i)→
      IsCompact {x : Y | ¬(x∈(A.chart p).source ∧ r<‖A.chart p x‖) ∧
        ∀ i,¬ (x∈(P i).U ∧ b i<(P i).σ x)}) :
    ∀ q,1<q→IsCompact {x : Y | q≤N x} := by
  intro q hq
  let ε := (q-1)/2
  have ε0 : 0<ε := half_pos (sub_pos.mpr hq)
  obtain ⟨r,rR,outR⟩ := out ε ε0
  choose c cN using fun i=>inside i ε ε0
  let b := fun i=>max ((P i).base) (c i)
  have K := core r rR b (fun i=>le_max_left _ _)
  apply K.of_isClosed_subset (isClosed_le continuous_const Nc)
  intro x hx
  refine ⟨?_,fun i hi=>?_⟩
  · rintro ⟨xs,xr⟩
    have E := le_abs_self (N x-1)
    have C := outR x xs xr.le
    change q≤N x at hx
    dsimp [ε] at C
    linarith only [E,C,hq,hx]
  · have E := le_abs_self (N x)
    have C := cN i x hi.1 ((le_max_right _ _).trans hi.2.le)
    change q≤N x at hx
    dsimp [ε] at C
    linarith only [E,C,hq,hx]

#print axioms rest_mass_actual_lapse_superlevels_from_the_closed_remainder_of_the_true_open_deep_tails
end
end EMClassification.Tod3.RestHarmonic

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Tod4 SpinClifford Recovery RestNewton
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem rest_mass_actual_positive_same_ADM_from_the_original_graph_and_its_closed_compact_end_remainder
    {Y I : Type*} [Fintype I] [Nonempty I]
    [TopologicalSpace Y] [PreconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [T2Space Y] [SecondCountableTopology Y] [NormalSpace Y]
    [SigmaCompactSpace Y] [LocallyCompactSpace Y] [ChartedSpace SpaceModel Y]
    [IsManifold CutModel ∞ Y]
    (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ)
    (Cgraph : ∀ y,RestMassActualAtlasFoliationChart A N Q y)
    (compat : ∀ φ : Y→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ→ restActualSpatialWrittenSmooth A φ)
    (p : Y)
    (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S0 : ℝ}
    (L : RestActualCriticalPhysicalData C τ S0)
    (tail : ∀ x : SpaceModel,S0<‖x‖→ restTimeWrittenSlice τ x∈V)
    (m : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 m))
    (W : RestMassOriginalPhysicalGraphFar C τ)
    (sameH : ∀ y∈restActualExteriorOpen W.R,A.metric p y=W.h y)
    (sameN : ∀ y∈restActualExteriorOpen W.R,N ((A.chart p).symm y)=W.N y)
    (onEnd : restActualExteriorOpen W.R⊆(A.chart p).target)
    (closedTail : ∀ r>W.R,IsClosed {x : Y | x∈(A.chart p).source ∧ r≤‖A.chart p x‖})
    (n₀ : GraphUnitSphere)
    (P : I→RestMassActualEscapingCollar A)
    (geometric : ∀ i,RestMassActualInnerPhysicalGeometry (P i) N)
    (sepInner : Pairwise (fun i j=>Disjoint (P i).U (P j).U))
    (sepOuter : ∀ i,Disjoint {x : Y | x∈(A.chart p).source ∧ W.R<‖A.chart p x‖} (P i).U)
    (deep : ∀ i,∀ a : ℝ,∃ y∈(P i).U,a≤(P i).σ y)
    (core : ∀ r>W.R,∀ b : I→ℝ,(∀ i,(P i).base≤b i)→
      IsCompact {x : Y | ¬(x∈(A.chart p).source ∧ r<‖A.chart p x‖) ∧
        ∀ i,¬ (x∈(P i).U ∧ b i<(P i).σ x)}) :
    Integrable (restMassActualAtlasLapseEnergy A N Q) A.volume ∧
      (∫ x,restMassActualAtlasLapseEnergy A N Q x ∂A.volume)=4*Real.pi*m ∧
      0<m ∧ ∀ x,0<N x ∧ N x<1 := by
  classical
  let dim : Module.finrank ℝ SpaceTimeModel=4 := finrank_euclideanSpace_fin
  let J := rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts A N Q Cgraph dim
  let D := restMassActualOriginalLapseJacobiDivergence A N Q Cgraph dim
  have Nc : Continuous N := rest_actual_native_written_smooth_is_continuous N J.1
  have hA := rest_mass_actual_original_atlas_metric_positive_produced A N Q Cgraph
  have ends (i : I) := rest_mass_actual_physical_inner_geometry_supplies_lapse_and_cutoffs
    (P i) N Nc hA (geometric i)
  have N0 (y : SpaceModel) (hy : y∈restActualExteriorOpen W.R) : 0≤W.N y :=
    sameN y hy ▸ (J.2.1 ((A.chart p).symm y)).le
  have outTrace : ∀ ε>0,∃ r>W.R,∀ x∈(A.chart p).source,r≤‖A.chart p x‖→|N x-1|≤ε := by
    intro ε ε0
    obtain ⟨r,hR,R⟩ := rest_mass_actual_original_lapse_uniform_on_same_harmonic_cut L tail m adm W N0 n₀ ε ε0
    refine ⟨r,hR,fun x hx hr=>?_⟩
    have yr : A.chart p x∈restActualExteriorOpen W.R := hR.trans_le hr
    rw [← (A.chart p).left_inv hx,sameN _ yr]
    exact R _ hr
  have levels := rest_mass_actual_lapse_superlevels_from_the_closed_remainder_of_the_true_open_deep_tails A p W.R P N Nc
    outTrace (fun i=>(ends i).1) core
  obtain ⟨outer,outerN⟩ := rest_mass_lapse_atlas_has_true_outer_sequence_limit A N p L tail m adm W
    J.2.1 sameN n₀
  let i0 : I := Classical.choice inferInstance
  obtain ⟨inner,innerN⟩ := (P i0).actual_inner_trace_has_genuine_sequence N (ends i0).1 (deep i0)
  obtain ⟨φ,K₀,f,r,rR,outSep,outZero,outClosed,outOff,outS,outRange,outMono,outCover,outI,outF,limF⟩ :=
    rest_mass_actual_same_ADM_outer_deep_exhaustion_is_produced A N Q Cgraph dim p smooth
      L tail m adm W sameH sameN onEnd closedTail
  let a := fun (i : I) (n : ℕ)=>(P i).base+(n:ℝ)
  let u : ℕ→Option I→Y→ℝ := fun n i=>match i with
    | none=>φ n
    | some j=>(P j).exhaustionCut n
  let K : ℕ→Option I→Set Y := fun n i=>match i with
    | none=>K₀ n
    | some j=>{x | x∈(P j).U ∧ a j n≤(P j).σ x}
  let η : Option I→ℕ→Y→ℝ := fun i n=>match i with
    | none=>fun _=>0
    | some j=>(P j).bandCompanion n
  let E : Finset (Option I) := Finset.univ
  have G (i : I) := (P i).exhaustion_cutoff_geometry
  have cl (n : ℕ) (i : Option I) (_ : i∈E) : IsClosed (K n i) := by
    cases i with
    | none=> exact outClosed n
    | some i=> exact (G i).1 n
  have disj (n : ℕ) (i : Option I) (_ : i∈E) (j : Option I) (_ : j∈E) (ij : i≠j) :
      Disjoint (K n i) (K n j) := by
    cases i with
    | none =>
      cases j with
      | none=> exact False.elim (ij rfl)
      | some j=> exact (sepOuter j).mono (outSep n) (fun _ hx=>hx.1)
    | some i =>
      cases j with
      | none=> exact ((sepOuter i).mono (outSep n) (fun _ hx : _=>hx.1)).symm
      | some j=> exact (sepInner (fun h=>ij (congrArg some h))).mono (fun _ hx=>hx.1) (fun _ hx=>hx.1)
  have off (n : ℕ) (i : Option I) (_ : i∈E) (x : Y) (hx : x∉K n i) : u n i x=1 := by
    cases i with
    | none=> exact outOff n x hx
    | some i=> exact (G i).2.1 n x hx
  have ranges (n : ℕ) (i : Option I) (x : Y) : 0≤u n i x ∧ u n i x≤1 := by
    cases i with
    | none=> exact outRange n x
    | some i=> exact (G i).2.2.2.1 n x
  have mono (n k : ℕ) (nk : n≤k) (i : Option I) (x : Y) : u n i x≤u k i x := by
    cases i with
    | none=> exact outMono n k nk x
    | some i=> exact (G i).2.2.2.2.1 n k nk x
  have cover (i : Option I) (_ : i∈E) (x : Y) : ∃ n,u n i x=1 := by
    cases i with
    | none=> exact outCover x
    | some i=> exact (G i).2.2.2.2.2 x
  have oneSmooth (n : ℕ) (i : Option I) (_ : i∈E) : restActualSpatialWrittenSmooth A (u n i) := by
    cases i with
    | none=> exact outS n
    | some i=> exact (G i).2.2.1 n
  have pack (n : ℕ) : restActualSpatialWrittenSmooth A (fun x=>∏ i∈E,u n i x) ∧
      HasCompactSupport (fun x=>∏ i∈E,u n i x) := by
    let k := fun i=>a i n+1
    have k0 (i : I) : (P i).base≤k i := by
      dsimp [k,a]
      linarith only [Nat.cast_nonneg (α:=ℝ) n]
    let B := {x : Y | ¬(x∈(A.chart p).source ∧ r n<‖A.chart p x‖) ∧
      ∀ i,¬ (x∈(P i).U ∧ k i<(P i).σ x)}
    refine rest_mass_actual_finite_product_cutoff_smooth_and_compact E (u n) B (core (r n) (rR n) k k0)
      (oneSmooth n) (fun x h=>?_ )
    by_cases hs : x∈(A.chart p).source ∧ r n<‖A.chart p x‖
    · exact ⟨none,Finset.mem_univ _,outZero n x hs.1 hs.2.le⟩
    · have hi : ∃ i,x∈(P i).U ∧ k i<(P i).σ x := by
        by_contra c
        exact h ⟨hs,fun i z=>c ⟨i,z⟩⟩
      obtain ⟨i,hi⟩ := hi
      exact ⟨some i,Finset.mem_univ _,((P i).exhaustion_cut_zero_deep_and_local_const_off_band n).1
        x hi.1 hi.2.le⟩
  have pair (n : ℕ) (i : Option I) (_ : i∈E) : Integrable (D.pairing (u n i)) A.volume := by
    cases i with
    | none=> exact outI n
    | some i=> exact (P i).inner_pairing_integrable D n
  have E₁ (i : I) := (ends i).2 (P i).bandCompanion (fun n=>by simp)
  have E₂ (i : I) := (ends i).2 (P i).exhaustionCut (fun n=>by simp)
  refine rest_mass_actual_initial_original_graph_finite_ends_energy_and_positive_ADM_mass
    A N Q Cgraph dim compat E none (Finset.mem_univ _) u K cl disj off
    (fun n i x=>(ranges n i x).1) (fun n i x=>(ranges n i x).2) mono cover
    (fun n=>(pack n).1) (fun n=>(pack n).2) m f limF outer inner outerN innerN levels η
    ?_ ?_ ?_ pair outF ?_ ?_
  · intro i _ no n
    cases i with
    | none=> exact False.elim (no rfl)
    | some i=> exact ((P i).companion_is_smooth_and_compact n).1
  · intro i _ no n
    cases i with
    | none=> exact False.elim (no rfl)
    | some i=> exact ((P i).companion_is_smooth_and_compact n).2
  · intro i _ no n x
    cases i with
    | none=> exact False.elim (no rfl)
    | some i=> exact (P i).same_companion_equals_one_on_actual_cutoff_derivative n x
  · intro i _ no n
    cases i with
    | none=> exact False.elim (no rfl)
    | some i=> exact ⟨(E₁ i).1 n,(E₂ i).1 n⟩
  · intro i _ no
    cases i with
    | none=> exact False.elim (no rfl)
    | some i=> exact ⟨(E₁ i).2,(E₂ i).2⟩

#print axioms rest_mass_actual_positive_same_ADM_from_the_original_graph_and_its_closed_compact_end_remainder
end
end EMClassification.Tod3.RestHarmonic

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Metric MeasureTheory StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem RestMassActualOneGraphNativeADMBook.mass_positive_from_finite_physical_ends_with_their_actual_closed_compact_remainder
    {I : Type*} [Fintype I] [Nonempty I]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ} {D : RestActualOriginalPhysicalEndReceipt H τ}
    {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) :
    let Y := OrbitSpace H.flow H.outside
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    letI : Nonempty Y := ⟨K.p⟩
    letI : SecondCountableTopology Y := H.actualOutsideOrbitSecondCountable
    ∀ P : I→RestMassActualEscapingCollar K.atlas,
      (∀ i,RestMassActualInnerPhysicalGeometry (P i) K.N) →
      Pairwise (fun i j=>Disjoint (P i).U (P j).U) →
      (∀ i,Disjoint {x|x∈(K.atlas.chart K.p).source ∧ K.late.R<‖(K.atlas.chart K.p) x‖} (P i).U) →
      (∀ i,∀ a : ℝ,∃ y∈(P i).U,a≤(P i).σ y) →
      (∀ r>K.late.R,∀ b : I→ℝ,(∀ i,(P i).base≤b i)→
        IsCompact {x|¬(x∈(K.atlas.chart K.p).source ∧ r<‖(K.atlas.chart K.p) x‖) ∧
          ∀ i,¬(x∈(P i).U ∧ b i<(P i).σ x)}) →
      Integrable (restMassActualAtlasLapseEnergy K.atlas K.N K.Q) K.atlas.volume ∧
      (∫ x,restMassActualAtlasLapseEnergy K.atlas K.N K.Q x ∂K.atlas.volume)=4*Real.pi*D.sameADMMass ∧
      0<D.sameADMMass ∧ ∀ x,0<K.N x ∧ K.N x<1 := by
  let Y := OrbitSpace H.flow H.outside
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : Nonempty Y := ⟨K.p⟩
  let _ : SecondCountableTopology Y := H.actualOutsideOrbitSecondCountable
  let _ : ChartedSpace SpaceModel Y := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ Y := H.actualOrbitIsManifold
  let _ : T2Space Y := H.actualOutsideOrbitT2
  let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (H:=SpaceModel) (M:=Y)
  let _ : SigmaCompactSpace Y := inferInstance
  let _ : NormalSpace Y := inferInstance
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  have sur : Function.Surjective H.actualOrbitProjection :=
    fun q=>⟨D.product (0,q),D.orbit 0 q⟩
  have pre : IsPreconnected (Set.univ : Set Y) := by
    have W := (isPreconnected_univ : IsPreconnected (Set.univ : Set H.outside)).image
      H.actualOrbitProjection H.actualOutsideOrbitOpenProjection.continuous.continuousOn
    have WW : H.actualOrbitProjection '' (Set.univ : Set H.outside) = (Set.univ : Set Y) :=
      Set.eq_univ_of_forall fun q=>let ⟨p,hp⟩:=sur q; ⟨p,Set.mem_univ p,hp⟩
    exact WW ▸ W
  let _ : PreconnectedSpace Y := ⟨pre⟩
  change ∀ P : I→RestMassActualEscapingCollar K.atlas,
      (∀ i,RestMassActualInnerPhysicalGeometry (P i) K.N) →
      Pairwise (fun i j=>Disjoint (P i).U (P j).U) →
      (∀ i,Disjoint {x|x∈(K.atlas.chart K.p).source ∧ K.late.R<‖(K.atlas.chart K.p) x‖} (P i).U) →
      (∀ i,∀ a : ℝ,∃ y∈(P i).U,a≤(P i).σ y) →
      (∀ r>K.late.R,∀ b : I→ℝ,(∀ i,(P i).base≤b i)→
        IsCompact {x|¬(x∈(K.atlas.chart K.p).source ∧ r<‖(K.atlas.chart K.p) x‖) ∧
          ∀ i,¬(x∈(P i).U ∧ b i<(P i).σ x)}) →
      Integrable (restMassActualAtlasLapseEnergy K.atlas K.N K.Q) K.atlas.volume ∧
      (∫ x,restMassActualAtlasLapseEnergy K.atlas K.N K.Q x ∂K.atlas.volume)=4*Real.pi*D.sameADMMass ∧
      0<D.sameADMMass ∧ ∀ x,0<K.N x ∧ K.N x<1
  intro P geom separate sepOut deep core
  have compat (φ : Y→ℝ) (φC : ContMDiff CutModel RModel ∞ φ) :
      restActualSpatialWrittenSmooth K.atlas φ := by
    intro p
    exact contMDiffOn_iff_contDiffOn.mp ((φC.contMDiffOn (s:=Set.univ)).comp
      (K.smoothCharts.2 p) (fun _ _=>Set.mem_univ _))
  have smooth (q x : Y) (hx : x∈(K.atlas.chart q).source∩(K.atlas.chart K.p).source) :
      ContDiffAt ℝ ∞ (K.atlas.transition q K.p) (K.atlas.chart q x) :=
    rest_mass_actual_native_chart_transition_cinfty _ _ x hx (K.smoothCharts.2 q) (K.smoothCharts.1 K.p)
  let C := (restMassActualSameOriginalWholeStationaryShear H τ D D.cutRadius le_rfl).toPhysicalChart
  let L := restMassActualWholeTubeCriticalData H τ D D.cutRadius le_rfl
  have tail (x : SpaceModel) (hx : D.cutRadius<‖x‖) :
      restTimeWrittenSlice τ x∈normActualRestPhysicalFarCoordinates D.cutRadius := by
    change D.cutRadius<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice τ x)‖
    rwa [rest_mass_actual_harmonic_slice_density_projection]
  let n : GraphUnitSphere := ⟨endUnitAxis 0,by
    apply Metric.mem_sphere.mpr
    rw [dist_zero_right,norm_original_end_axis_unit]⟩
  exact rest_mass_actual_positive_same_ADM_from_the_original_graph_and_its_closed_compact_end_remainder
    K.atlas K.N K.Q K.foliation compat K.p smooth L tail D.sameADMMass
    (rest_mass_actual_whole_tube_has_same_ADM H τ D D.cutRadius le_rfl)
    K.late (fun _ h=>K.sameMetric h) (fun _ h=>K.sameLapse h) K.endChart K.closedTail
    n P geom separate sepOut deep core

#print axioms RestMassActualOneGraphNativeADMBook.mass_positive_from_finite_physical_ends_with_their_actual_closed_compact_remainder
end
end EMClassification.Tod3.RestHarmonic

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

structure RestMassActualFinitePhysicalGraphEndsWithClosedCore
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) (I : Type*) [Fintype I] where
  P : I→RestMassActualEscapingCollar K.atlas
  geometry : letI : MeasurableSpace (OrbitSpace H.flow H.outside) := borel _
    ∀ i,RestMassActualInnerPhysicalGeometry (P i) K.N
  separate : Pairwise (fun i j=>Disjoint (P i).U (P j).U)
  outsideDisjoint : ∀ i,Disjoint {x|x∈(K.atlas.chart K.p).source ∧ K.late.R<‖(K.atlas.chart K.p) x‖} (P i).U
  deep : ∀ i,∀ a : ℝ,∃ y∈(P i).U,a≤(P i).σ y
  compactCore : ∀ r>K.late.R,∀ b : I→ℝ,(∀ i,(P i).base≤b i)→
    IsCompact {x|¬(x∈(K.atlas.chart K.p).source ∧ r<‖(K.atlas.chart K.p) x‖) ∧
      ∀ i,¬(x∈(P i).U ∧ b i<(P i).σ x)}

theorem RestMassActualOneGraphNativeADMBook.exact_unit_original_data_from_finite_open_ends_and_their_closed_core
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) {I : Type*} [Fintype I] [Nonempty I]
    (ends : RestMassActualFinitePhysicalGraphEndsWithClosedCore K I)
    (s : ℝ) (sC : D.cutRadius<s) (s0 : 0<s) :
    ∃ pos : 0<D.sameADMMass,(∀ x,0<K.N x ∧ K.N x<1) ∧
    let M := D.sameADMMass
    let C := D.A.toPhysicalChart
    let Qe := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
    let Qm := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
    let Q := ((Qe:ℂ)-Complex.I*(Qm:ℂ))/(M:ℂ)
    let q := restActualChargeNormalizingPhase Q
    let β := Real.sqrt (Complex.normSq Q)
    let U := (C.toActualMassUnits M pos).toActualChargePhase q
      (rest_mass_actual_single_phase_normalizes_signed_charge Q).1
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart ∘
      restActualMassCoordinateDilation M
    0≤β ∧ Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut U (τ/M))) atTop (𝓝 1) ∧
    (∀ r>0,D.cutRadius<M*r→
      restActualPhysicalOrientedFarSphericalAverage (U.twoForm true) (τ/M) U.orientation r=β ∧
      restActualPhysicalOrientedFarSphericalAverage (U.twoForm false) (τ/M) U.orientation r=0) ∧
    ∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r) →
      Tendsto (fun r : ℝ=>(r:ℂ)*(U.ernst ψ (restTimeWrittenSlice (τ/M) (x r))-1))
        atTop (𝓝 (-2:ℂ)) ∧
      Tendsto (fun r : ℝ=>(r:ℂ)*U.complexPotential (restTimeWrittenSlice (τ/M) (x r)))
        atTop (𝓝 (β:ℂ)) := by
  obtain ⟨_,_,pos,lapse⟩ := K.mass_positive_from_finite_physical_ends_with_their_actual_closed_compact_remainder ends.P ends.geometry
    ends.separate ends.outsideDisjoint ends.deep ends.compactCore
  exact ⟨pos,lapse,rest_mass_actual_receipt_one_true_mass_unit_and_duality_phase H τ D pos s sC s0⟩

#print axioms RestMassActualOneGraphNativeADMBook.exact_unit_original_data_from_finite_open_ends_and_their_closed_core
end
end EMClassification.Tod3.RestHarmonic

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem RestMassActualOneGraphNativeADMBook.finite_physical_ends_nonempty_with_their_actual_closed_compact_core
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) (tag : K.hasNativeWindows)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    {I : Type*} [Fintype I] (ends : RestMassActualFinitePhysicalGraphEndsWithClosedCore K I) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u → Nonempty I := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro us
  by_cases hh : Nonempty I
  · exact hh
  have eliminate (i : I) : False := hh ⟨i⟩
  let E := K.atlas.chart K.p
  have noInner (r : ℝ) (hr : K.late.R<r) :
      IsCompact {x|¬(x∈E.source ∧ r<‖E x‖)} := by
    have core := ends.compactCore (r+1) (hr.trans (lt_add_of_pos_right r zero_lt_one))
      (fun _=>0) (fun i=>(eliminate i).elim)
    have isOpenTail : IsOpen {x|x∈E.source ∧ r<‖E x‖} :=
      E.continuousOn.norm.isOpen_inter_preimage E.open_source isOpen_Ioi
    apply core.of_isClosed_subset isOpenTail.isClosed_compl
    intro x hx
    refine ⟨?_,fun i=>(eliminate i).elim⟩
    intro h
    exact hx ⟨h.1,(lt_add_of_pos_right r zero_lt_one).trans h.2⟩
  exact (K.original_horizon_excludes_no_inner_ends tag cut noInner us).elim

theorem RestMassActualOneGraphNativeADMBook.exact_units_from_any_finite_physical_open_ends_with_their_closed_core
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) (tag : K.hasNativeWindows)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    {I : Type*} [Fintype I] (ends : RestMassActualFinitePhysicalGraphEndsWithClosedCore K I)
    (s : ℝ) (sC : D.cutRadius<s) (s0 : 0<s) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u → Nonempty I ∧
    ∃ pos : 0<D.sameADMMass,(∀ x,0<K.N x ∧ K.N x<1) ∧
    let M := D.sameADMMass
    let C := D.A.toPhysicalChart
    let Qe := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
    let Qm := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
    let Q := ((Qe:ℂ)-Complex.I*(Qm:ℂ))/(M:ℂ)
    let q := restActualChargeNormalizingPhase Q
    let β := Real.sqrt (Complex.normSq Q)
    let U := (C.toActualMassUnits M pos).toActualChargePhase q
      (rest_mass_actual_single_phase_normalizes_signed_charge Q).1
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart ∘
      restActualMassCoordinateDilation M
    0≤β ∧ Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut U (τ/M))) atTop (𝓝 1) ∧
    (∀ r>0,D.cutRadius<M*r→
      restActualPhysicalOrientedFarSphericalAverage (U.twoForm true) (τ/M) U.orientation r=β ∧
      restActualPhysicalOrientedFarSphericalAverage (U.twoForm false) (τ/M) U.orientation r=0) ∧
    ∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r) →
      Tendsto (fun r : ℝ=>(r:ℂ)*(U.ernst ψ (restTimeWrittenSlice (τ/M) (x r))-1))
        atTop (𝓝 (-2:ℂ)) ∧
      Tendsto (fun r : ℝ=>(r:ℂ)*U.complexPotential (restTimeWrittenSlice (τ/M) (x r)))
        atTop (𝓝 (β:ℂ)) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro us
  let _ : Nonempty I := K.finite_physical_ends_nonempty_with_their_actual_closed_compact_core tag cut ends us
  exact ⟨inferInstance,K.exact_unit_original_data_from_finite_open_ends_and_their_closed_core ends s sC s0⟩

#print axioms RestMassActualOneGraphNativeADMBook.finite_physical_ends_nonempty_with_their_actual_closed_compact_core
#print axioms RestMassActualOneGraphNativeADMBook.exact_units_from_any_finite_physical_open_ends_with_their_closed_core
end
end EMClassification.Tod3.RestHarmonic
