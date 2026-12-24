import integration_tod3.SpinActualMarkedRegularizationIntegrable

/-! C30R §8. No estimate at an artificial start of a cylinder is
required. The unit-slab volume and the native height gradient are
only estimated on the genuine deep parts. The existing compact
physical core covers the entire intermediate range for both prices. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff Manifold ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_all_end_slabs_from_only_deep_native_volume_and_the_compact_core
    (D : ActualSpinEndHeightCover M I) (R V : ℝ) (R₂ : 2≤R) (V₀ : 0≤V)
    (deep : ∀ (i : I) (k : ℕ),R≤(k:ℝ)→
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal V) :
    ∃ W : ℝ,0≤W ∧ ∀ (i : I) (k : ℕ),
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal W := by
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  let K := {x : M | D.height x≤R+1}
  have Rs : 2≤R+1 := by linarith only [R₂]
  have C : IsCompact K := by
    change IsCompact {x : M | D.height x≤R+1}
    rw [D.height_actual_sublevel (R+1) Rs]
    exact D.core (R+1) Rs
  let W := max (A.volume K).toReal V
  refine ⟨W,V₀.trans (le_max_right _ _),fun i k=>?_⟩
  by_cases H : R≤(k:ℝ)
  · exact (deep i k H).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · have incl : {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}⊆K := by
      rintro x ⟨hx,hd⟩
      change D.height x≤R+1
      rw [D.height_on_end i hx]
      exact (actual_spin_depth_profile_price _ (D.depthNonnegative i x hx)).2.trans
        (hd.2.trans (add_le_add (le_of_not_ge H) le_rfl))
    refine (measure_mono incl).trans ?_
    have KF : A.volume K≠⊤ := C.measure_lt_top.ne
    simpa only [ENNReal.ofReal_toReal KF] using
      (ENNReal.ofReal_le_ofReal (le_max_left (A.volume K).toReal V))

theorem ActualSpinEndHeightCover.actual_the_same_height_and_depth_have_equal_native_gradients_at_every_deep_point
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (i : I) (p x : M) (xp : x∈(A.chart p).source) (xl : x∈D.tail i) (deep : 2<D.depth i x) :
    F.nativeScalarGradient p (D.height ∘ (A.chart p).symm) (A.chart p x)=
      F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x) := by
  let e := A.chart p
  let y := e x
  have yt : y∈e.target := e.map_source xp
  have pos := ((D.depthSmooth i x xl).contMDiffAt ((D.tailOpen i).mem_nhds xl)).continuousAt
  have E : D.height=ᶠ[𝓝 x] D.depth i := by
    filter_upwards [(D.tailOpen i).eventually_mem xl,pos.eventually (lt_mem_nhds deep)] with z hz hi
    rw [D.height_on_end i hz,actual_spin_depth_profile_far _ hi.le]
  have T : Tendsto e.symm (𝓝 y) (𝓝 x) := by
    simpa only [y,e.left_inv xp] using
      (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds yt)).tendsto
  unfold ActualC30RMarkedSpinLift.nativeScalarGradient
  rw [(E.comp_tendsto T).fderiv_eq (𝕜:=ℝ)]

theorem ActualSpinEndHeightCover.actual_global_native_depth_price_from_only_the_deep_ends_and_the_compact_core
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (R B : ℝ) (R₂ : 2≤R)
    (deep : ∀ i x,x∈D.tail i→R≤D.depth i x→∃ p,∃ _ : x∈(A.chart p).source,
      let g := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
      dot g g≤B^2) :
    ∃ C : ℝ,0≤C ∧ (∀ x,F.physicalScalarGradientLength D.height x≤C) ∧
      ∀ i x,x∈D.tail i→2<D.depth i x→∃ p,∃ _ : x∈(A.chart p).source,
        let g := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        dot g g≤C ^ 2 := by
  let K := {x : M | D.height x≤R}
  let g := F.physicalScalarGradientLength D.height
  have gs := actual_smooth_physical_scalar_reads_native inverse D.height_smooth
  have gc : Continuous g := F.actualPhysicalScalarGradientLength_continuous D.height gs
  have Kc : IsCompact K := by
    change IsCompact {x : M | D.height x≤R}
    rw [D.height_actual_sublevel R R₂]
    exact D.core R R₂
  have far (x : M) (hx : x∉K) : g x≤|B| := by
    have hR : R<D.height x := lt_of_not_ge hx
    obtain ⟨i,xi,sd,_⟩ := D.actual_high_height_reads_one_end_germ x (R₂.trans_lt hR)
    rw [D.height_on_end i xi,actual_spin_depth_profile_far _ sd.le] at hR
    obtain ⟨p,hp,bd⟩ := deep i x xi hR.le
    let w := F.nativeScalarGradient x (D.height ∘ (A.chart x).symm) (A.chart x x)
    let u := F.nativeScalarGradient p (D.height ∘ (A.chart p).symm) (A.chart p x)
    let v := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
    have same : dot w w=dot u u :=
      F.actual_marked_scalar_gradient_square_reads_same_actual_chart D.height gs (A.memSource x) hp
    have depth : u=v :=
      D.actual_the_same_height_and_depth_have_equal_native_gradients_at_every_deep_point F i p x hp xi sd
    have price : dot v v≤B ^ 2 := bd
    change Real.sqrt (dot w w)≤|B|
    rw [same,depth]
    exact (Real.sqrt_le_sqrt price).trans_eq (Real.sqrt_sq_eq_abs B)
  obtain ⟨C,C₀,hC⟩ : ∃ C : ℝ,0≤C ∧ ∀ x,g x≤C := by
    by_cases ne : K.Nonempty
    · obtain ⟨x,hx,mx⟩ := Kc.exists_isMaxOn ne gc.continuousOn
      refine ⟨max (g x) |B|,(abs_nonneg B).trans (le_max_right _ _),fun y=>?_⟩
      by_cases hy : y∈K
      · exact (mx hy).trans (le_max_left _ _)
      · exact (far y hy).trans (le_max_right _ _)
    · exact ⟨|B|,abs_nonneg _,fun x=>far x (fun h=>ne ⟨x,h⟩)⟩
  refine ⟨C,C₀,hC,fun i x xi sd=>⟨x,A.memSource x,?_⟩⟩
  let w := F.nativeScalarGradient x (D.height ∘ (A.chart x).symm) (A.chart x x)
  have eg := D.actual_the_same_height_and_depth_have_equal_native_gradients_at_every_deep_point F i x x (A.memSource x) xi sd
  dsimp only
  rw [←eg]
  change dot w w≤C ^ 2
  have price : Real.sqrt (dot w w)≤C := hC x
  have U := pow_le_pow_left₀ (Real.sqrt_nonneg (dot w w)) price 2
  rwa [Real.sq_sqrt (ActualC30RMarkedSpinLift.actual_gradient_dot_nonnegative w)] at U

theorem ActualSpinEndHeightCover.actual_the_deep_native_metric_and_true_compact_core_pay_global_C30R_weight_integrability_and_annular_volumes
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (R B V : ℝ) (R₂ : 2≤R) (V₀ : 0≤V)
    (vol : ∀ (i : I) (k : ℕ),R≤(k:ℝ)→
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal V)
    (native : ∀ i x,x∈D.tail i→R≤D.depth i x→∃ p,∃ _ : x∈(A.chart p).source,
      let g := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
      dot g g≤B^2) :
    Integrable (D.markedPhysicalRegularizationDensity F) A.volume ∧
      ∃ W : ℝ,0≤W ∧ ∀ k : ℕ,A.volume (D.height ⁻¹' Icc (k:ℝ) ((k:ℝ)+1))≤ENNReal.ofReal W := by
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  obtain ⟨C,_,_,G⟩ := D.actual_global_native_depth_price_from_only_the_deep_ends_and_the_compact_core F inverse R B R₂ native
  obtain ⟨U,_,H⟩ := D.actual_all_end_slabs_from_only_deep_native_volume_and_the_compact_core (A:=A) R V R₂ V₀ vol
  exact ⟨D.actual_marked_physical_regularization_density_integrable F inverse C U G H,
    D.actual_unit_height_slabs_of_same_marked_ends A.volume U H⟩

#print axioms ActualSpinEndHeightCover.actual_all_end_slabs_from_only_deep_native_volume_and_the_compact_core
#print axioms ActualSpinEndHeightCover.actual_the_same_height_and_depth_have_equal_native_gradients_at_every_deep_point
#print axioms ActualSpinEndHeightCover.actual_global_native_depth_price_from_only_the_deep_ends_and_the_compact_core
#print axioms ActualSpinEndHeightCover.actual_the_deep_native_metric_and_true_compact_core_pay_global_C30R_weight_integrability_and_annular_volumes
end
end EMClassification.Tod3.SpinEnd
