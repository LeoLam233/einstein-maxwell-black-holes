import TOD6_ACTUAL_POSITIVE_TEST_R3
import TOD6_ACTUAL_SUPPORT_STATIONARY_R2
import HORIZON_POSITIVE_TEST_RETURNS

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The actual compact smooth tests in the invariant physical
ray region, as a submodule for the original signed distribution. -/
def nullAreaTestSpace (V : Set M) : Submodule ℝ (M → ℝ) where
  carrier := {f | ContMDiff STModel 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ V}
  zero_mem' := by
    refine ⟨contMDiff_const,?_,by simp⟩
    change IsCompact (tsupport (0 : M → ℝ))
    simp
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,?_⟩
    apply (closure_minimal (t := tsupport f ∪ tsupport g) _ (isClosed_closure.union isClosed_closure)).trans
      (union_subset hf.2.2 hg.2.2)
    intro x hx
    by_contra hn
    have h0 : f x = 0 := by by_contra h; exact hn (Or.inl (subset_closure h))
    have h1 : g x = 0 := by by_contra h; exact hn (Or.inr (subset_closure h))
    exact hx (by change f x + g x = 0; rw [h0,h1,zero_add])
  smul_mem' := by
    intro c f hf
    refine ⟨contMDiff_const.mul hf.1,nullArea_test_const_mul_compact hf.2.1 c,?_⟩
    change tsupport (fun x => c*f x) ⊆ V
    exact (nullArea_test_const_mul_tsupport f c).trans hf.2.2

def actualNullAreaDistribution_linear (P V : Set M) :
    nullAreaTestSpace V →ₗ[ℝ] ℝ where
  toFun f := H.actualNullAreaDistribution P f.val
  map_add' f g := H.actualNullAreaDistribution_add P f.property.1 g.property.1
    f.property.2.1 g.property.2.1
  map_smul' c f := H.actualNullAreaDistribution_const_mul P f.property.1 c

theorem actualNullAreaDistribution_linear_local (P V : Set M)
    {f g : nullAreaTestSpace V}
    (h : ∀ x ∈ H.actualNullAreaSupport P V, ∀ᶠ y in 𝓝 x, f.val y = g.val y) :
    H.actualNullAreaDistribution_linear P V f = H.actualNullAreaDistribution_linear P V g := by
  let d := f-g
  have hOff : Disjoint (tsupport d.val) (H.actualNullAreaSupport P V) := by
    apply Set.disjoint_left.mpr
    intro x hxd hx
    have h0 : d.val =ᶠ[𝓝 x] (0 : M → ℝ) := by
      filter_upwards [h x hx] with y hy
      change f.val y-g.val y = 0
      rw [hy,sub_self]
    exact (notMem_tsupport_iff_eventuallyEq.mpr h0) hxd
  have hz := H.actualNullAreaDistribution_eq_zero_of_offSupport d.property.1 d.property.2.1
    d.property.2.2 hOff
  change H.actualNullAreaDistribution_linear P V (f-g) = 0 at hz
  rw [map_sub,sub_eq_zero] at hz
  exact hz

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [MeasurableSpace M] [BorelSpace M] in
theorem nullAreaTestSpace_smooth_mul (V : Set M) {q : M → ℝ}
    (hq : ContMDiff STModel 𝓘(ℝ) ∞ q) (f : nullAreaTestSpace V) :
    (fun x => q x * f.val x) ∈ nullAreaTestSpace V := by
  have hS : tsupport (fun x => q x*f.val x) ⊆ tsupport f.val :=
    closure_minimal (fun _ h => subset_closure (fun hz => h (by simp [hz]))) isClosed_closure
  exact ⟨hq.mul f.property.1,f.property.2.1.of_isClosed_subset isClosed_closure hS,
    hS.trans f.property.2.2⟩

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [MeasurableSpace M] [BorelSpace M] in
theorem nullAreaTestSpace_recurrence_polynomial {ι : Type*} (V : Set M)
    (s : Finset ι) (f : ι → nullAreaTestSpace V) :
    (fun x => 1-∏ j ∈ s, (1-(f j).val x)) ∈ nullAreaTestSpace V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,sub_self]
    change (0 : M → ℝ) ∈ nullAreaTestSpace V
    exact (nullAreaTestSpace V).zero_mem
  | @insert i s hi ih =>
    let g : nullAreaTestSpace V := ⟨_,ih⟩
    have hq : ContMDiff STModel 𝓘(ℝ) ∞ (fun x => 1-(f i).val x) :=
      contMDiff_const.sub (f i).property.1
    have hb := (nullAreaTestSpace V).add_mem (f i).property (nullAreaTestSpace_smooth_mul V hq g)
    convert hb using 1
    funext x
    simp only [Finset.prod_insert hi]
    change 1 - (1-(f i).val x) * (∏ j ∈ s, (1-(f j).val x)) =
        (f i).val x + (1-(f i).val x) * (1-∏ j ∈ s, (1-(f j).val x))
    ring

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_linear
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_linear_local
#print axioms EMClassification.ClassificationInput.nullAreaTestSpace_recurrence_polynomial
