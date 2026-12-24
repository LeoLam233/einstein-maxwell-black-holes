import integration_tod3.SpinActualNativeMetricLocalExtension
import integration_tod3.SpinActualCompactCollarPartition

/-! A true compact cutoff can localize a physical h-chart neighborhood
without imposing whole-space smoothness on the original h and source.
The extension agrees with all originals on one common neighborhood of
the tested compact set; positive metric extension uses convexity. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

theorem actual_native_compact_neighborhood_subchart
    {K Ω : Set SpaceModel} (kc : IsCompact K) (O : IsOpen Ω) (ks : K⊆Ω) :
    ∃ L : Set SpaceModel,IsCompact L ∧ K⊆interior L ∧ L⊆Ω := by
  classical
  choose P pc pi ps using fun y : K=>exists_compact_subset O (ks y.property)
  let U := fun y : K=>interior (P y)
  have h (y : K) : y.val∈U y := pi y
  obtain ⟨N,Nc⟩ := kc.elim_finite_subcover U (fun _=>isOpen_interior)
    (fun y hy=>mem_iUnion.mpr ⟨⟨y,hy⟩,h ⟨y,hy⟩⟩)
  let L := ⋃ y∈N,P y
  have C : IsCompact L := N.isCompact_biUnion (fun y _=>pc y)
  refine ⟨L,C,?_,?_⟩
  · exact Nc.trans (iUnion₂_subset fun y hy=>interior_mono (subset_iUnion₂ (s:=fun z _=>P z) y hy))
  · exact iUnion₂_subset (fun y _=>ps y)

theorem actual_native_compact_spatial_plateau
    {K Ω : Set SpaceModel} (kc : IsCompact K) (O : IsOpen Ω) (ks : K⊆Ω) :
    ∃ χ : SpaceModel→ℝ,ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ⊆Ω ∧
      (∀ y,χ y∈Icc (0:ℝ) 1) ∧ χ=ᶠ[𝓝ˢ K] (fun _=>1) := by
  obtain ⟨L,lc,kl,ls⟩ := actual_native_compact_neighborhood_subchart kc O ks
  obtain ⟨χ,one,zero,b⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,SpaceModel)) (n:=(⊤ : ENat)) kc.isClosed kl
  have support : Function.support (χ : SpaceModel→ℝ)⊆L := by
    intro z hz
    by_contra hzs
    exact hz (zero z hzs)
  have ts : tsupport (χ : SpaceModel→ℝ)⊆L := closure_minimal support lc.isClosed
  exact ⟨χ,χ.contMDiff.contDiff,lc.of_isClosed_subset isClosed_closure ts,ts.trans ls,b,one⟩

theorem actual_native_cutoff_local_smooth_product
    {Ω : Set SpaceModel} (O : IsOpen Ω) (χ f : SpaceModel→ℝ)
    (C : ContDiff ℝ ∞ χ) (cs : tsupport χ⊆Ω) (D : ContDiffOn ℝ ∞ f Ω) :
    ContDiff ℝ ∞ (fun y=>χ y*f y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x∈Ω
  · exact C.contDiffAt.mul (D.contDiffAt (O.mem_nhds h))
  · have B : x∉tsupport χ := fun hx=>h (cs hx)
    have R : ∀ᶠ y in 𝓝 x,y∉tsupport χ := isClosed_closure.isOpen_compl.mem_nhds B
    have E : (fun y=>χ y*f y)=ᶠ[𝓝 x] (fun _=>0) :=
      R.mono (fun y hy=>show χ y*f y=0 by rw [image_eq_zero_of_notMem_tsupport hy,zero_mul])
    exact contDiffAt_const.congr_of_eventuallyEq E

def actualNativeSpatialExtendMetric (χ : SpaceModel→ℝ) (h : SpatialCov2) : SpatialCov2 :=
  fun y=>χ y • h y + (1-χ y) • (1:SpinRealMatrix)

theorem actual_native_cutoff_metric_extension
    {Ω : Set SpaceModel} (O : IsOpen Ω) (χ : SpaceModel→ℝ) (h : SpatialCov2)
    (C : ContDiff ℝ ∞ χ) (cs : tsupport χ⊆Ω) (cb : ∀ y,χ y∈Icc (0:ℝ) 1)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (S : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) :
    let g := actualNativeSpatialExtendMetric χ h
    (∀ i j,ContDiff ℝ ∞ (fun y=>g y i j)) ∧
      (∀ y i j,g y i j=g y j i) ∧ ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (g y) v := by
  dsimp only
  let g := actualNativeSpatialExtendMetric χ h
  have off (y : SpaceModel) (hy : y∉Ω) : χ y=0 :=
    image_eq_zero_of_notMem_tsupport (fun z=>hy (cs z))
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact (actual_native_cutoff_local_smooth_product O χ (fun y=>h y i j) C cs (H i j)).add
      ((contDiff_const.sub C).mul contDiff_const)
  · intro y i j
    by_cases hy : y∈Ω
    · simp only [actualNativeSpatialExtendMetric,Matrix.add_apply,Matrix.smul_apply,
        smul_eq_mul,S y hy i j,Matrix.one_apply,eq_comm]
    · simp [actualNativeSpatialExtendMetric,off y hy,Matrix.one_apply,eq_comm]
  · intro y v hv
    by_cases hy : y∈Ω
    · change 0<spinPhysicalQuadratic (χ y • h y+(1-χ y) • (1:SpinRealMatrix)) v
      rw [actual_spin_affine_quadratic]
      rcases lt_or_eq_of_le (cb y).1 with hp | hp
      · exact add_pos_of_pos_of_nonneg (mul_pos hp (P y hy v hv))
          (mul_nonneg (sub_nonneg.mpr (cb y).2) (actual_spin_identity_quadratic_pos v hv).le)
      · rw [←hp,zero_mul,sub_zero,one_mul,zero_add]
        exact actual_spin_identity_quadratic_pos v hv
    · simpa [g,actualNativeSpatialExtendMetric,off y hy] using actual_spin_identity_quadratic_pos v hv

theorem actual_native_cutoff_metric_extension_germ
    {K : Set SpaceModel} (χ : SpaceModel→ℝ) (h : SpatialCov2)
    (one : χ=ᶠ[𝓝ˢ K] (fun _=>1)) : actualNativeSpatialExtendMetric χ h=ᶠ[𝓝ˢ K] h :=
  one.mono (fun y hy=>by
    change χ y=1 at hy
    simp [actualNativeSpatialExtendMetric,hy])

#print axioms actual_native_compact_spatial_plateau
#print axioms actual_native_cutoff_metric_extension
#print axioms actual_native_cutoff_metric_extension_germ
end
end EMClassification.Tod3.SpinClifford

