import TOD4_TOD5_S1_ACTUAL_RAW_PHYSICAL_AUXILIARY_GEOMETRY_PRODUCES_ITS_OWN_SMOOTH_NEAR_DIAGONAL_LOG_ROOMS

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The auxiliary Log of the genuine ambient inverse flow is a
smooth native displacement on a real open room. The proof composes
that very physical return map with the same native pair inverse. -/
theorem ActualS1AuxiliaryLogRoom.smooth_displacement_of_true_ambient_return
    {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x} {O : Set M} {p : M}
    (R : ActualS1AuxiliaryLogRoom H V O p) (G : M→M) (U : Set M) (Uo : IsOpen U)
    (GS : ContMDiffOn STModel STModel ∞ G U)
    (pair : ∀ x∈U,(x,G x)∈R.pair) :
    let e := extChartAt STModel p
    let N := e.target∩e.symm ⁻¹' U
    let v := fun z=>(R.E.symm (z,e (G (e.symm z)))).2
    IsOpen N∧U⊆e.source∩e ⁻¹' N∧ContDiffOn ℝ ∞ v N ∧
    ∀ x∈U,chartBackward p x (v (e x))=R.vector x (G x) := by
  intro e N v
  have No : IsOpen N := (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) Uo
  have UE : U⊆e.source∩e ⁻¹' N := by
    intro x X
    have expo : x∈e.source := (pair x X).1.1
    refine ⟨expo,e.map_source expo,?_⟩
    change e.symm (e x)∈U
    rwa [e.left_inv expo]
  let h := e∘G∘e.symm
  have eS : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ (extChartAt STModel p) (chartAt SpaceTimeModel p).source)
  have hS : ContDiffOn ℝ ∞ h N :=
    contMDiffOn_iff_contDiffOn.mp (eS.comp
      (GS.comp ((contMDiffOn_extChartAt_symm p).mono inter_subset_left) (fun y Y=>Y.2))
      (fun y Y=>(pair (e.symm y) Y.2).1.2))
  have pos : MapsTo (fun z=>(z,h z)) N R.W := by
    intro y Y
    have Z := (pair (e.symm y) Y.2).2
    change (e (e.symm y),e (G (e.symm y)))∈R.W at Z
    rwa [e.right_inv Y.1] at Z
  refine ⟨No,UE,contDiff_snd.contDiffOn.comp (R.WS.comp (contDiff_id.contDiffOn.prodMk hS) pos)
    (fun _ _=>mem_univ _),?_⟩
  intro x X
  change chartBackward p x (R.E.symm (e x,e (G (e.symm (e x))))).2=
    chartBackward p x (R.E.symm (e x,e (G x))).2
  rw [e.left_inv (UE X).1]

end
end EMClassification
#print axioms EMClassification.ActualS1AuxiliaryLogRoom.smooth_displacement_of_true_ambient_return
