import TOD4_GRAPH_ACTUAL_PHYSICAL_ATLAS_NULL_TRANSFER_R3
import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_SAME_SMOOTH_L2_R2

/-! Return the original variational height's written smooth
representative to a genuinely open physical neighborhood.
Only the equivalence of null sets of the two original measures
is used, and no assumptions are made on its off-chart values. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]

theorem actualFilling_native_smooth_written_height_returns_same_physical_AE
    (A : ActualSpatialMetricAtlas B) (p x : B) (xp : x∈(A.chart p).source)
    (eS : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (V : Opens SpaceModel) (Vt : (V:Set SpaceModel)⊆(A.chart p).target)
    (xV : A.chart p x∈V)
    (u : B→ℝ) (uM : Measurable u) (q : SpaceModel→ℝ) (qS : ContDiffOn ℝ ∞ q V)
    (qEq : q=ᵐ[(volume : Measure SpaceModel).restrict V] u∘(A.chart p).symm) :
    ∃ U : Opens B,x∈U ∧ ∃ v : B→ℝ,
      ContMDiffOn CutModel 𝓘(ℝ) ∞ v U ∧ v=ᵐ[A.volume.restrict U] u := by
  classical
  let e := A.chart p
  let U : Opens B :=
    ⟨e.source∩e ⁻¹' (V:Set SpaceModel),e.continuousOn.isOpen_inter_preimage e.open_source V.isOpen⟩
  let v := (U:Set B).piecewise (q∘e) (fun _=>0)
  have UI : e '' (U:Set B)=V := by
    ext y
    constructor
    · rintro ⟨z,h,rfl⟩
      exact h.2
    · intro h
      have ht := Vt h
      have Eq := e.right_inv ht
      refine ⟨e.symm y,⟨e.map_target ht,?_⟩,Eq⟩
      change e (e.symm y)∈V
      rwa [Eq]
  have cv : ContMDiffOn CutModel 𝓘(ℝ) ∞ (q∘e) U :=
    (contMDiffOn_iff_contDiffOn.mpr qS).comp (eS.mono inter_subset_left)
      (fun _ h=>h.2)
  have vS : ContMDiffOn CutModel 𝓘(ℝ) ∞ v U :=
    cv.congr (fun _ h=>piecewise_eq_of_mem _ _ _ h)
  have vM : Measurable v :=
    cv.continuousOn.measurable_piecewise continuous_const.continuousOn U.isOpen.measurableSet
  refine ⟨U,⟨xp,xV⟩,v,vS,?_⟩
  apply actualGraph_physical_atlas_ae_equal_from_same_chart A p U U.isOpen.measurableSet
    inter_subset_left v u vM uM
  change (v∘e.symm)=ᵐ[(volume : Measure SpaceModel).restrict (e '' (U:Set B))] u∘e.symm
  rw [UI]
  filter_upwards [qEq,ae_restrict_mem V.isOpen.measurableSet] with y h hy
  have E := e.right_inv (Vt hy)
  have mx : e.symm y∈U := by
    refine ⟨e.map_target (Vt hy),?_⟩
    change e (e.symm y)∈V
    rwa [E]
  change v (e.symm y)=u (e.symm y)
  rw [show v (e.symm y)=q (e (e.symm y)) from piecewise_eq_of_mem _ _ _ mx,E]
  exact h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_smooth_written_height_returns_same_physical_AE