import TOD4_GRAPH_ACTUAL_FILLING_WEIGHTED_CHART_RECONSTRUCTION_R2
import TOD4_GRAPH_ACTUAL_FILLING_L2_EXTENSION_OPERATORS_R2

/-! Square partition reconstructs precisely the original physical
scalar from the same written local products, even for L² data.
The change of measure protects actual representatives at the
chart boundary, where the weights vanish. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [Fintype ι]

theorem actualFilling_physical_compact_chart_AE_lifts_back
    (A : ActualSpatialMetricAtlas B) (p : B) (K : Set B)
    (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart p).source)
    (u v : SpaceModel→ℝ)
    (H : u=ᵐ[(volume : Measure SpaceModel).restrict (A.chart p '' K)] v) :
    K.indicator (fun x=>u (A.chart p x))=ᵐ[A.volume] K.indicator (fun x=>v (A.chart p x)) := by
  let e := A.chart p
  let q := actualFillingPhysicalChartForward e
  let η := A.volume.restrict K
  let ν := (volume : Measure SpaceModel).restrict (e '' K)
  obtain ⟨_,_,P⟩ := actualFilling_physical_compact_chart_forward_volume A p K Kc Kn Ks
  let Mp : MeasurePreserving q η (η.map q) := ⟨actualFilling_physical_chart_forward_measurable e,rfl⟩
  have H' : u=ᵐ[η.map q] v := H.filter_mono (Measure.absolutelyContinuous_of_le_smul P).ae_le
  have j := Mp.quasiMeasurePreserving.ae_eq_comp H'
  apply actualFilling_indicator_preserves_restricted_ae A.volume K Kc.isClosed.measurableSet
  filter_upwards [j,ae_restrict_mem Kc.isClosed.measurableSet] with x h hx
  change u (q x)=v (q x) at h
  rw [show q x = e x from actualFilling_physical_chart_forward_same_on_source e x (Ks hx)] at h
  exact h

omit [TopologicalSpace B] [T2Space B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] [Fintype ι] in
private theorem sum_native_L2_coe (μ : Measure B) (s : Finset ι)
    (f : ι→Lp ℝ 2 μ) :
    ((∑ i∈s,f i : Lp ℝ 2 μ):B→ℝ)=ᵐ[μ] fun x=>∑ i∈s,f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change ((0:Lp ℝ 2 μ):B→ℝ)=ᵐ[μ] (0 : B→ℝ)
    exact Lp.coeFn_zero ℝ 2 μ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j∈s,f j),ih] with x hx e
    rw [Finset.sum_insert hi,hx]
    change f i x+(∑ j∈s,f j) x=f i x+∑ j∈s,f j x
    rw [e]

theorem actualFilling_square_partition_reads_same_global_L2_scalar
    (A : ActualSpatialMetricAtlas B) (p : ι→B) (β : ι→B→ℝ)
    (K : ι→Set B) (KC : ∀ k,IsCompact (K k)) (KN : ∀ k,(K k).Nonempty)
    (Ksrc : ∀ k,K k⊆(A.chart (p k)).source)
    (βK : ∀ k,tsupport (β k)⊆K k) (unit : ∀ x,∑ k,(β k x)^2=1)
    (u : Lp ℝ 2 A.volume)
    (v : ∀ k,Lp ℝ 2 ((volume : Measure SpaceModel).restrict (A.chart (p k) '' K k)))
    (R : ∀ k,Lp ℝ 2 ((volume : Measure SpaceModel).restrict (A.chart (p k) '' K k)) →L[ℝ] Lp ℝ 2 A.volume)
    (Hr : ∀ k,(R k (v k):B→ℝ)=ᵐ[A.volume]
      fun x=>β k x * (K k).indicator (fun z=>v k (A.chart (p k) z)) x)
    (Hv : ∀ k,(v k : SpaceModel→ℝ)=ᵐ[(volume : Measure SpaceModel).restrict (A.chart (p k) '' K k)]
      fun y=>β k ((A.chart (p k)).symm y)*u ((A.chart (p k)).symm y)) :
    (∑ k,R k (v k))=u := by
  classical
  have H (k : ι) : (R k (v k):B→ℝ)=ᵐ[A.volume] fun x=>(β k x)^2*u x := by
    have Q := actualFilling_physical_compact_chart_AE_lifts_back A (p k) (K k)
      (KC k) (KN k) (Ksrc k) _ _ (Hv k)
    filter_upwards [Hr k,Q] with x hx hq
    rw [hx,hq]
    by_cases s : x∈K k
    · rw [indicator_of_mem s,(A.chart (p k)).left_inv (Ksrc k s)]
      ring
    · rw [indicator_of_notMem s,image_eq_zero_of_notMem_tsupport (fun z=>s (βK k z))]
      ring
  apply Lp.ext
  filter_upwards [sum_native_L2_coe A.volume Finset.univ (fun k=>R k (v k)),eventually_all.mpr H]
    with x E Q
  change (∑ k,R k (v k) : Lp ℝ 2 A.volume) x=u x
  rw [E]
  simp only [Q,←Finset.sum_mul,unit,one_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_compact_chart_AE_lifts_back
#print axioms EMClassification.Tod4.actualFilling_square_partition_reads_same_global_L2_scalar