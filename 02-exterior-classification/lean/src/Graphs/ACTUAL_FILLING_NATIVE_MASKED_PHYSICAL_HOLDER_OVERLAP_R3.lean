import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_ACTUAL_OVERLAP_TUBE
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_MASKED_APPROXIMANT_PHYSICAL_RETURN
import TOD4_SCHAUDER_ACTUAL_COMPACT_SMOOTH_HOLDER_R3

/-! A load patched on one original physical chart is uniformly
Hölder when reread on every chosen bounded core of the same
manifold. Only its fixed mask and actual changes of chart
enter the constants. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

theorem actualFilling_masked_physical_load_uniform_Holder_on_true_overlap
    (e q : OpenPartialHomeomorph B SpaceModel)
    (eC : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ e e.source)
    (qC : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ q.symm q.target)
    (U : Set SpaceModel) (Uc : IsCompact U) (Uv : Convex ℝ U) (Ut : U⊆q.target)
    (diam : ∀ x∈U,∀ y∈U,‖x-y‖≤1)
    (η : B→ℝ) (ηC : ContMDiff CutModel 𝓘(ℝ) ∞ η) (ηS : tsupport η⊆e.source)
    (α : ℝ) (α₀ : 0<α) (α₁ : α≤1) :
    ∃ M≥0,∀ f : SpaceModel→ℝ,∀ F≥0,actualNewtonScalarHolderBound α F f→
      ActualGraphLocalScalarHolderBound U α (M*F) (fun x=>η (q.symm x)*f (e (q.symm x))) := by
  classical
  let m := η∘q.symm
  let a := e∘q.symm
  let O := q.target∩q.symm ⁻¹' e.source
  let K := {y : SpaceModel| y∈U ∧ q.symm y∈tsupport η}
  have Oo : IsOpen O :=
    q.continuousOn_symm.isOpen_inter_preimage q.open_target e.open_source
  have kO : K⊆O := fun _ h=>⟨Ut h.1,ηS h.2⟩
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp Uc
  have Q : Continuous (fun y : U=>q.symm y.val) :=
    continuousOn_iff_continuous_domRestrict.mp (q.continuousOn_symm.mono Ut)
  let L := {y : U|q.symm y.val∈tsupport η}
  have Lc : IsCompact L := ((isClosed_tsupport η).preimage Q).isCompact
  have KL : ((↑) : U→SpaceModel) '' L=K := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · exact fun h=>⟨⟨y,h.1⟩,h.2,rfl⟩
  have Kc : IsCompact K := KL ▸ Lc.image continuous_subtype_val
  have aC : ContDiffOn ℝ ∞ a O := contMDiffOn_iff_contDiffOn.mp
    (eC.comp (qC.mono inter_subset_left) (fun _ h=>h.2))
  obtain ⟨ε,ε₀,Lp,L₀,lp⟩ := actualFilling_true_C1_chart_uniform_near_pair_tube O K Oo Kc kO a
    (aC.of_le (by simp))
  have mC : ContDiffOn ℝ ∞ m q.target :=
    contMDiffOn_iff_contDiffOn.mp
      ((ηC.contMDiffOn : ContMDiffOn CutModel 𝓘(ℝ) ∞ η univ).comp qC (fun _ _=>mem_univ _))
  obtain ⟨J,J₀,JM⟩ := actualGraph_Holder_coefficient_from_smooth_actual_range U U Uc Uv id m
    (fun y hy=>((mC.contDiffAt (q.open_target.mem_nhds (Ut hy))).of_le (by simp)))
    α 1 α₀ α₁ zero_le_one (fun _ h=>h) diam (fun _ _ _ _=>by simp)
  have mH : ActualGraphLocalScalarHolderBound U α J m := JM
  let M := J+J*Lp^α+2*J/ε^α
  have M₀ : 0≤M := by dsimp [M]; positivity
  refine ⟨M,M₀,?_⟩
  intro f F F₀ FH
  have side (x : SpaceModel) (xU : x∈U) (y : SpaceModel) (_yU : y∈U)
      (xz : m x≠0) (d : ‖x-y‖<ε) : ‖a x-a y‖≤Lp*‖x-y‖ :=
    lp x ⟨xU,subset_tsupport η xz⟩ y d
  have H := actualFilling_Holder_cutoff_term_same_overlap_price U α ε J Lp F
    α₀.le ε₀ J₀ L₀ F₀ m a f mH FH side
  have E : J*F+J*F*Lp^α+2*J*F/ε^α=M*F := by dsimp [M]; ring
  rwa [E] at H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_masked_physical_load_uniform_Holder_on_true_overlap