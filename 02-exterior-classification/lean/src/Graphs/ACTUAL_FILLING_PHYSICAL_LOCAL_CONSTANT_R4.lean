import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CUBE_WEAK_R4
import TOD4_GRAPH_ACTUAL_PHYSICAL_ATLAS_NULL_TRANSFER_R3

/-! Local zero native gradient forces the same rough physical
representative to be constant around the original point, not
around a replacement chart point or in a replacement measure. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinCompactness
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

theorem actualFilling_physical_chart_weak_zero_reads_same_local_constant
    (A : ActualSpatialMetricAtlas B) (p x : B) (hx : x∈(A.chart p).source)
    (O : Opens SpaceModel) (Ot : (O:Set SpaceModel)⊆(A.chart p).target)
    (Ox : A.chart p x∈O) (u : B→ℝ) (uM : Measurable u)
    (U : MemLp (u ∘ (A.chart p).symm) 2 ((volume : Measure SpaceModel).restrict O))
    (lU : LocallyIntegrableOn (u ∘ (A.chart p).symm ∘ actualSpaceCubeCL.symm)
      (actualCubeImageOpen O O.isOpen) cubeLebesgue)
    (D : ∀ i : Ix3,TestedWeakDerivative volume O (endUnitAxis i)
      (u ∘ (A.chart p).symm) (fun _=>0)) :
    ∃ S : Opens B,x∈S ∧ ∃ c : ℝ,u=ᵐ[A.volume.restrict S] (fun _=>c) := by
  let e := A.chart p
  let L := actualSpaceCubeCL
  let Q := actualCubeImageOpen O O.isOpen
  let z := L (e x)
  let w := u ∘ e.symm ∘ L.symm
  have Z : z∈Q := by
    change L.symm (L (e x))∈O
    rw [L.symm_apply_apply]
    exact Ox
  have W := actualFilling_native_cube_same_scalar_memLp O (u ∘ e.symm) U
  have Wd (i : Ix3) : TestedWeakDerivative cubeLebesgue Q (cubeCoordinate i) w (fun _=>0) :=
    actualFilling_native_cube_same_weak_derivative O (u ∘ e.symm) (fun _=>0) i (D i)
  obtain ⟨r,r₀,rQ,c,cu⟩ :=
    actualFilling_cube_L2_zero_gradient_locally_constant Q z Z w W lU Wd
  let T := L ⁻¹' ball z r
  let S := e.source ∩ e ⁻¹' T
  have sO : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have C := (L.continuous.comp_continuousOn e.continuousOn).continuousAt (e.open_source.mem_nhds ha.1)
    exact inter_mem (e.open_source.mem_nhds ha.1) (C (isOpen_ball.mem_nhds ha.2))
  have sX : x∈S := ⟨hx,mem_ball_self r₀⟩
  have TT : T⊆e.target := by
    intro y hy
    have V := rQ hy
    change L.symm (L y)∈O at V
    rw [L.symm_apply_apply] at V
    exact Ot V
  have im : e '' S=T := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha.2
    · intro hy
      exact ⟨e.symm y,⟨e.map_target (TT hy),by change e (e.symm y)∈T; rwa [e.right_inv (TT hy)]⟩,
        e.right_inv (TT hy)⟩
  have M := actual_spaceCubeEquiv_preserves_cube_restrict (ball z r) measurableSet_ball
  have eqT : (actualSpaceCubeEquiv ⁻¹' ball z r)=T := by ext y; simp [T,L,actual_spaceCubeEquiv_sameCL]
  rw [eqT] at M
  have V := M.quasiMeasurePreserving.ae_eq_comp cu
  have ue : (u ∘ e.symm)=ᵐ[(volume : Measure SpaceModel).restrict T] (fun _=>c) := by
    simpa only [Function.comp_def,w,L,actual_spaceCubeEquiv_sameCL,actualSpaceCubeCL.symm_apply_apply] using V
  refine ⟨⟨S,sO⟩,sX,c,?_⟩
  apply actualGraph_physical_atlas_ae_equal_from_same_chart A p S sO.measurableSet
    inter_subset_left u (fun _=>c) uM measurable_const
  rwa [im]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_chart_weak_zero_reads_same_local_constant