import TOD4_S1_ACTUAL_TEMPORAL_VERTICAL_TRUE_SMOOTH_ROOM_R5

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

/-- Transport the actual signed fixed-time inverse to the physical
original spacetime. Its exact forward and reverse domains retain both
real native side conditions; smoothness is on these genuine ambient
open rooms, including beyond a copied face. -/
theorem actualS1_native_fixed_time_inverse_is_physical_open_smooth_diffeomorphism
    (p : M) (E : OpenPartialHomeomorph SpaceTimeModel SpaceTimeModel)
    (F : ContDiffOn ℝ ∞ E E.source) (G : ContDiffOn ℝ ∞ E.symm E.target) :
    let e := extChartAt STModel p
    ∃ J : OpenPartialHomeomorph M M,
      J.source=e.source∩e ⁻¹' E.source∩(E∘e) ⁻¹' e.target ∧
      J.target=e.source∩e ⁻¹' E.target∩(E.symm∘e) ⁻¹' e.target ∧
      (∀ x,J x=e.symm (E (e x))) ∧ (∀ x,J.symm x=e.symm (E.symm (e x))) ∧
      ContMDiffOn STModel STModel ∞ J J.source ∧ ContMDiffOn STModel STModel ∞ J.symm J.target := by
  intro e
  let A := e.source∩e ⁻¹' E.source∩(E∘e) ⁻¹' e.target
  let B := e.source∩e ⁻¹' E.target∩(E.symm∘e) ⁻¹' e.target
  let f := e.symm∘E∘e
  let g := e.symm∘E.symm∘e
  have eC : ContinuousOn e e.source := continuousOn_extChartAt p
  have esO : IsOpen e.source := isOpen_extChartAt_source p
  have etO : IsOpen e.target := isOpen_extChartAt_target p
  have Ao : IsOpen A :=
    (E.continuousOn.comp (eC.mono inter_subset_left) (fun x X=>X.2)).isOpen_inter_preimage
      (eC.isOpen_inter_preimage esO E.open_source) etO
  have Bo : IsOpen B :=
    (E.symm.continuousOn.comp (eC.mono inter_subset_left) (fun x X=>X.2)).isOpen_inter_preimage
      (eC.isOpen_inter_preimage esO E.open_target) etO
  have xread (x : M) (X : x∈A) : e (f x)=E (e x) := e.right_inv X.2
  have yread (x : M) (X : x∈B) : e (g x)=E.symm (e x) := e.right_inv X.2
  have mapf (x : M) (X : x∈A) : f x∈B := by
    refine ⟨⟨e.map_target X.2,?_⟩,?_⟩
    · change e (f x)∈E.target
      rw [xread x X]
      exact E.map_source X.1.2
    · change E.symm (e (f x))∈e.target
      rw [xread x X,E.left_inv X.1.2]
      exact e.map_source X.1.1
  have mapg (x : M) (X : x∈B) : g x∈A := by
    refine ⟨⟨e.map_target X.2,?_⟩,?_⟩
    · change e (g x)∈E.source
      rw [yread x X]
      exact E.map_target X.1.2
    · change E (e (g x))∈e.target
      rw [yread x X,E.right_inv X.1.2]
      exact e.map_source X.1.1
  have gf (x : M) (X : x∈A) : g (f x)=x := by
    change e.symm (E.symm (e (f x)))=x
    rw [xread x X,E.left_inv X.1.2,e.left_inv X.1.1]
  have fg (x : M) (X : x∈B) : f (g x)=x := by
    change e.symm (E (e (g x)))=x
    rw [yread x X,E.right_inv X.1.2,e.left_inv X.1.1]
  have eS : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ (extChartAt STModel p) (chartAt SpaceTimeModel p).source)
  have eT : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) STModel ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm p
  have FS : ContMDiffOn STModel STModel ∞ f A :=
    eT.comp ((contMDiffOn_iff_contDiffOn.mpr F).comp (eS.mono (fun x X=>X.1.1))
      (fun x X=>X.1.2)) (fun x X=>X.2)
  have GS : ContMDiffOn STModel STModel ∞ g B :=
    eT.comp ((contMDiffOn_iff_contDiffOn.mpr G).comp (eS.mono (fun x X=>X.1.1))
      (fun x X=>X.1.2)) (fun x X=>X.2)
  let J : OpenPartialHomeomorph M M :=
    { toFun := f
      invFun := g
      source := A
      target := B
      map_source' := mapf
      map_target' := mapg
      left_inv' := gf
      right_inv' := fg
      open_source := Ao
      open_target := Bo
      continuousOn_toFun := FS.continuousOn
      continuousOn_invFun := GS.continuousOn }
  exact ⟨J,rfl,rfl,fun _=>rfl,fun _=>rfl,FS,GS⟩

end
end EMClassification
#print axioms EMClassification.actualS1_native_fixed_time_inverse_is_physical_open_smooth_diffeomorphism
