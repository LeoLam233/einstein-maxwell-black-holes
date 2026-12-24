import integration_tod3.RestActualOrderedOuterShells
import integration_tod3.RestActualAtlasLapseEnergy

/-! Turning true compact Stokes into the original one-end lapse energy.
We construct the falloff tests here from the actual compact core;
integrability, and in particular energy zero when M=0, are outputs. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem RestActualSpatialDivergenceField.pairing_zero_of_locally_constant
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A) (φ : M→ℝ) (x : M) (c : ℝ)
    (hc : φ=ᶠ[𝓝 x](fun _=>c)) : W.pairing φ x=0 := by
  let e := A.chart x
  have xs := A.memSource x
  have G : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have H := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source xs))).tendsto
    rwa [e.left_inv xs] at H
  have E : (φ ∘ e.symm)=ᶠ[𝓝 (e x)](fun _=>c) := hc.comp_tendsto G
  unfold RestActualSpatialDivergenceField.pairing
  rw [E.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) c (e x)).fderiv]
  rfl

theorem RestActualSpatialDivergenceField.native_global_compact_separate_pairings
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [SecondCountableTopology M] [T2Space M] [NormalSpace M]
    [SigmaCompactSpace M] [LocallyCompactSpace M] [ChartedSpace SpaceModel M]
    [IsManifold CutModel ∞ M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A)
    (compatible : ∀ u : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ u → restActualSpatialWrittenSmooth A u)
    (u : M→ℝ) (us : restActualSpatialWrittenSmooth A u) (uK : HasCompactSupport u) :
    Integrable (fun x=>u x*W.divergence x) A.volume ∧
      (∫ x,u x*W.divergence x ∂A.volume)= -(∫ x,W.pairing u x ∂A.volume) := by
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have hP : HasCompactSupport (W.pairing u) := by
    apply uK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport u)
    intro x hx
    by_contra no
    have Z : ∀ᶠ y in 𝓝 x,y∉tsupport u := (isClosed_tsupport u).isOpen_compl.mem_nhds no
    have R : u=ᶠ[𝓝 x](fun _=>(0:ℝ)) := Z.mono (fun _ hy=>image_eq_zero_of_notMem_tsupport hy)
    exact hx (W.pairing_zero_of_locally_constant u x 0 R)
  have hE : HasCompactSupport (fun x=>u x*W.divergence x) := by
    apply uK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport u)
    intro x hx
    by_contra no
    exact hx (by
      change u x*W.divergence x=0
      rw [image_eq_zero_of_notMem_tsupport no,zero_mul])
  have C : Continuous (fun x=>u x*W.divergence x) :=
    (rest_actual_native_written_smooth_is_continuous u us).mul W.divContinuous
  have I : Integrable (fun x=>u x*W.divergence x) A.volume := C.integrable_of_hasCompactSupport hE
  have IP : Integrable (W.pairing u) A.volume := (W.pairing_continuous u us).integrable_of_hasCompactSupport hP
  have Z := W.native_global_compact_test compatible u us uK
  rw [integral_add I IP] at Z
  exact ⟨I,eq_neg_of_add_eq_zero_left Z⟩

theorem rest_mass_actual_no_inner_outer_exhaustions_produce_full_energy
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [SecondCountableTopology M] [T2Space M] [NormalSpace M]
    [SigmaCompactSpace M] [LocallyCompactSpace M] [ChartedSpace SpaceModel M]
    [IsManifold CutModel ∞ M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A) (E0 : ∀ x,0≤W.divergence x)
    (p : M) (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    (compatible : ∀ u : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ u → restActualSpatialWrittenSmooth A u)
    (R m : ℝ) (J : Ix3→SpaceModel→ℝ)
    (Jc : ∀ i,ContinuousOn (J i) (restActualExteriorOpen R))
    (endChart : restActualExteriorOpen R⊆(A.chart p).target)
    (closedTail : ∀ a>R,IsClosed {x : M | x∈(A.chart p).source∧a≤‖A.chart p x‖})
    (compactCore : ∀ b>R,IsCompact {x : M | ¬ (x∈(A.chart p).source∧b<‖A.chart p x‖)})
    (native : ∀ y∈(A.chart p).target,∀ i,J i y=
      actualHorizontalChartDensity (A.metric p) y*W.vector p y i)
    (L : Tendsto (restActualExteriorAngularFlux J) atTop (𝓝 m)) :
    Integrable W.divergence A.volume ∧ (∫ x,W.divergence x ∂A.volume)=m := by
  let e := A.chart p
  obtain ⟨a,b,Ha,ab,disjoint,flux⟩ := rest_actual_choose_ordered_outer_shells R m J Jc L
  have H (n : ℕ) := rest_actual_exterior_one_end_has_true_compact_radial_cutoff A p smooth
    (a n) (b n) (ab n).2.1 (ab n).2.2 (closedTail _ (ab n).1)
    (compactCore _ ((ab n).1.trans (ab n).2.2))
  choose φ hφ using H
  have read (n : ℕ) (x : M) (hx : x∈e.source) :
      φ n x=1-actualMPRadialRise (a n) (b n) ‖e x‖ := by
    have E := ((hφ n).2.2.1 (e x) (e.map_source hx)).eq_of_nhds
    change φ n (e.symm (e x))=1-actualMPRadialRise (a n) (b n) ‖e x-(0:SpaceModel)‖ at E
    rwa [e.left_inv hx,sub_zero] at E
  have off (n : ℕ) (x : M) (hx : x∉e.source) : φ n x=1 := ((hφ n).2.2.2 x hx).eq_of_nhds
  have range (n : ℕ) (x : M) : 0≤φ n x ∧ φ n x≤1 := by
    by_cases hx : x∈e.source
    · rw [read n x hx]
      have aB := (ab n).2.2
      let r := ‖e x‖
      have h0 := actual_MP_rise_mono (a n) (b n) aB (min_le_right (a n) r)
      have h1 := actual_MP_rise_mono (a n) (b n) aB (le_max_right (b n) r)
      rw [actual_MP_rise_zero _ _ _ aB (min_le_left _ _)] at h0
      rw [actual_MP_rise_one _ _ _ aB (le_max_left _ _)] at h1
      exact ⟨sub_nonneg.mpr h1,sub_le_self _ h0⟩
    · rw [off n x hx]
      exact ⟨zero_le_one,le_rfl⟩
  have mono (i j : ℕ) (hij : i≤j) (x : M) : φ i x≤φ j x := by
    rcases hij.eq_or_lt with rfl|hh
    · rfl
    by_cases hx : x∈e.source
    · by_cases h : ‖e x‖≤a j
      · rw [read j x hx,actual_MP_rise_zero _ _ _ (ab j).2.2 h,sub_zero]
        exact (range i x).2
      · have B : b i≤‖e x‖ := (disjoint i j hh).trans (le_of_not_ge h)
        rw [read i x hx,actual_MP_rise_one _ _ _ (ab i).2.2 B,sub_self]
        exact (range j x).1
    · rw [off i x hx,off j x hx]
  have cover (x : M) : ∃ n,φ n x=1 := by
    by_cases hx : x∈e.source
    · obtain ⟨n,h⟩ := (Ha.eventually_ge_atTop ‖e x‖).exists
      exact ⟨n,by rw [read n x hx,actual_MP_rise_zero _ _ _ (ab n).2.2 h,sub_zero]⟩
    · exact ⟨0,off 0 x hx⟩
  have P (n : ℕ) := W.native_global_compact_separate_pairings compatible (φ n) (hφ n).1 (hφ n).2.1
  have E (n : ℕ) : (∫ x,φ n x*W.divergence x ∂A.volume)=
      restActualExteriorAngularAverage J (a n) (b n) := by
    have T := rest_actual_native_end_cutoff_pairing_reads_same_shell W p (φ n) (hφ n).1
      R (a n) (b n) (ab n).1 (ab n).2.1 (ab n).2.2 J Jc
      (fun x hx=>endChart ((ab n).1.trans_le hx.1))
      native (hφ n).2.2.1
      (fun x hx=>W.pairing_zero_of_locally_constant (φ n) x 1 ((hφ n).2.2.2 x hx))
    rw [(P n).2,T,neg_neg]
  exact rest_mass_actual_nondecreasing_smooth_test_exhaustion A.volume φ
    (fun n=>(rest_actual_native_written_smooth_is_continuous (φ n) (hφ n).1).measurable)
    (fun n x=>(range n x).1) (fun n x=>(range n x).2) mono cover
    W.divergence W.divContinuous.measurable E0 (fun n=>(P n).1) m (flux.congr (fun n=>(E n).symm))

#print axioms RestActualSpatialDivergenceField.pairing_zero_of_locally_constant
#print axioms RestActualSpatialDivergenceField.native_global_compact_separate_pairings
#print axioms rest_mass_actual_no_inner_outer_exhaustions_produce_full_energy
end
end EMClassification.Tod3.RestHarmonic
