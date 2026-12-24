import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_ODE_UNIQUE_LOCAL_EXTENSIONS
import TOD4_S1_ACTUAL_CUTOFF_OF_ONE_TRUE_PHYSICAL_CONSTANT_OBSERVER_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]

/-- Along a connected positive-time interval, genuine arcs glued
through different native charts are unique. The same chart and
the same smooth germ are required only at an actual common
point; at no step is a global physical coordinate assumed. -/
theorem actualS1_physical_inward_curves_are_unique_by_same_native_ode_germs
    (I : Set ℝ) (Io : IsOpen I) (Ic : IsPreconnected I)
    (f g : ℝ→M) (fc : ContinuousOn f I) (gc : ContinuousOn g I)
    (common : ∀ t∈I,f t=g t→∃ p : M,∃ A : SpaceTimeModel→SpaceTimeModel,
      let e := extChartAt STModel p
      f t∈e.source ∧ ContDiffAt ℝ 1 A (e (f t)) ∧
      (∀ᶠ s in 𝓝 t,f s∈e.source∧g s∈e.source ∧
        HasDerivAt (e∘f) (A (e (f s))) s ∧ HasDerivAt (e∘g) (A (e (g s))) s))
    (t : ℝ) (T : t∈I) (J : f t=g t) :
    EqOn f g I := by
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp Ic
  let Z : Set I := {t | f t=g t}
  have fc' : Continuous (fun t : I=>f t) := continuousOn_iff_continuous_domRestrict.mp fc
  have gc' : Continuous (fun t : I=>g t) := continuousOn_iff_continuous_domRestrict.mp gc
  have Zc : IsClosed Z := isClosed_eq fc' gc'
  have Zo : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro t T
    have E : f t=g t := T
    obtain ⟨p,A,ft,AS,C⟩ := common t.val t.property E
    let e := extChartAt STModel p
    have gt : g t∈e.source := E ▸ ft
    have hf : ContinuousAt f t.val := (fc t.val t.property).continuousAt (Io.mem_nhds t.property)
    have hg : ContinuousAt g t.val := (gc t.val t.property).continuousAt (Io.mem_nhds t.property)
    have cf : ContinuousAt (e∘f) t.val :=
      ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds ft)).comp hf
    have cg : ContinuousAt (e∘g) t.val :=
      ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds gt)).comp hg
    obtain ⟨K,V,Vn,L⟩ := AS.exists_lipschitzOnWith
    have V' : V∈𝓝 (e (g t)) := by rwa [←E]
    have F : ∀ᶠ s in 𝓝 t.val,HasDerivAt (e∘f) (A ((e∘f) s)) s∧(e∘f) s∈V := by
      filter_upwards [C,cf.tendsto.eventually (show V∈𝓝 ((e∘f) t.val) from Vn)] with s S V
      exact ⟨S.2.2.1,V⟩
    have G : ∀ᶠ s in 𝓝 t.val,HasDerivAt (e∘g) (A ((e∘g) s)) s∧(e∘g) s∈V := by
      filter_upwards [C,cg.tendsto.eventually (show V∈𝓝 ((e∘g) t.val) from V')] with s S V
      exact ⟨S.2.2.2,V⟩
    have n := ODE_solution_unique_of_eventually (v:=fun _=>A) (s:=fun _=>V)
      (Eventually.of_forall fun _=>L) F G (congrArg e E)
    have k : ∀ᶠ s in 𝓝 t.val,f s=g s := by
      filter_upwards [C,n] with s S J
      exact e.injOn S.1 S.2.1 J
    exact continuous_subtype_val.continuousAt.tendsto.eventually k
  have Zall := (show IsClopen Z from ⟨Zc,Zo⟩).eq_univ ⟨⟨t,T⟩,J⟩
  intro s S
  have A : (⟨s,S⟩ : I)∈Z := Zall.symm ▸ mem_univ _
  exact A

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_physical_inward_curves_are_unique_by_same_native_ode_germs
