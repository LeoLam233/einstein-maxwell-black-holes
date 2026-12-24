import integration_tod3.SpinActualSpatialAtlasScalar
import integration_tod3.SpinActualPhysicalEndHeight

/-! The bounded scalar needed on the measured original half is a
consequence of the actual signed double's own end prices. On its true
compact core the very same scalar is continuous in the genuine native
charts. No independent global scalar estimate is assumed. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SpatialChartCovariance
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]

theorem the_same_actual_spatial_atlas_and_its_measured_end_exhaustion_pay_one_global_original_scalar_bound_on_the_positive_half
    (D : ActualSpinEndHeightCover M I) (A : ActualSpatialMetricAtlas M) (U : Set M)
    (sm : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (ends : ∀i,∃ T C : ℝ,∀x∈U∩D.tail i,T≤D.height x→
      |actualNativeFullScalarCurvature (A.metric x) (A.chart x x)|≤C) :
    ∃B≥0,∀q : U,|actualSpatialAtlasScalarCurvature A q.val|≤B := by
  classical
  choose T C bound using ends
  let sumT := ∑ i : I,max 0 (T i)
  let sumC := ∑ i : I,max 0 (C i)
  have spanT (i : I) : max 0 (T i)≤sumT := by
    exact Finset.single_le_sum (f:=fun j=>max 0 (T j)) (fun j hj=>le_max_left _ _) (Finset.mem_univ i)
  have spanC (i : I) : max 0 (C i)≤sumC := by
    exact Finset.single_le_sum (f:=fun j=>max 0 (C j)) (fun j hj=>le_max_left _ _) (Finset.mem_univ i)
  let r := 2+sumT
  have sumT₀ : 0≤sumT := by
    unfold sumT
    exact Finset.sum_nonneg (fun j hj=>le_max_left _ _)
  have r2 : 2≤r := le_add_of_nonneg_right sumT₀
  have Tg (i : I) : T i≤r :=
    (le_max_right _ _).trans ((spanT i).trans (le_add_of_nonneg_left (by norm_num)))
  let K := (⋃ i,{x : M|x∈D.tail i ∧ r<D.depth i x})ᶜ
  have kc : IsCompact K := D.core r r2
  let R := actualSpatialAtlasScalarCurvature A
  have Rc : Continuous R := (actual_spatial_atlas_scalar_production A sm sym pos).1
  have compactImage : IsCompact ((fun q=>|R q|) '' K) := kc.image Rc.abs
  obtain ⟨B₀,control⟩ := compactImage.bddAbove
  refine ⟨max 0 (max B₀ sumC),le_max_left _ _,fun q=>?_⟩
  by_cases h : q.val∈K
  · exact (control ⟨q.val,h,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have inEnd : q.val∈⋃ i,{x : M|x∈D.tail i ∧ r<D.depth i x} := by
      by_contra notIn
      exact h notIn
    obtain ⟨i,hq,deep⟩ := mem_iUnion.mp inEnd
    have H : D.height q.val=D.depth i q.val := by
      rw [D.height_on_end i hq,actual_spin_depth_profile_far _ (r2.trans deep.le)]
    have phys := bound i q.val ⟨q.property,hq⟩ (H.symm ▸ (Tg i).trans deep.le)
    exact phys.trans ((le_max_right _ _).trans ((spanC i).trans ((le_max_right _ _).trans (le_max_right _ _))))

#print axioms the_same_actual_spatial_atlas_and_its_measured_end_exhaustion_pay_one_global_original_scalar_bound_on_the_positive_half
end
end EMClassification.Tod3.SpinEnd
