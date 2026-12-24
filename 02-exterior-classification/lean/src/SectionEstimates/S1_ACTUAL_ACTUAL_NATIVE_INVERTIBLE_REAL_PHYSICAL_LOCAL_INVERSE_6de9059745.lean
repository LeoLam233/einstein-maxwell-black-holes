import TOD4_S1_ACTUAL_EXISTING_ROOM_INVERSE_WHOLE_OPEN_SMOOTH_R2
import TOD4_TOD5_S1_ACTUAL_GENUINE_AMBIENT_FORWARD_RETURN_DIFFEO_PAYS_AN_INVERTIBLE_JET_IN_THE_SAME_TRUE_NATIVE_SOURCE_AND_TARGET_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

/-- Turn the true smooth physical native chart into its actual
open partial homeomorphism, with no extension of its domain. -/
def actualS1PhysicalOpenExtendedChart (p : M) : OpenPartialHomeomorph M SpaceTimeModel :=
  { toPartialEquiv := extChartAt STModel p
    open_source := isOpen_extChartAt_source p
    open_target := isOpen_extChartAt_target p
    continuousOn_toFun := continuousOn_extChartAt p
    continuousOn_invFun := continuousOn_extChartAt_symm p }

set_option maxHeartbeats 2000000 in
/-- Invert the same smooth physical thickened projection, using
its genuine local chart differential. On the whole selected true
physical source room, the resulting open partial homeomorphism is
exactly that projection. -/
theorem actualS1_true_native_jet_gives_a_genuine_local_physical_projection_inverse
    (π : M→M) (Y : Set M) (Yo : IsOpen Y)
    (PS : ContMDiffOn STModel STModel ∞ π Y)
    (p q x : M) (X : x∈Y)
    (P : x∈(extChartAt STModel p).source) (Q : π x∈(extChartAt STModel q).source)
    (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (J : HasFDerivAt ((extChartAt STModel q)∘π∘(extChartAt STModel p).symm)
      L.toContinuousLinearMap (extChartAt STModel p x)) :
    ∃ E : OpenPartialHomeomorph M M,x∈E.source∧E.source⊆Y∧EqOn π E E.source := by
  let e := actualS1PhysicalOpenExtendedChart p
  let f := actualS1PhysicalOpenExtendedChart q
  let z := e x
  let g := f∘π∘e.symm
  have U : IsOpen (Y∩π ⁻¹' f.source) :=
    PS.continuousOn.isOpen_inter_preimage Yo f.open_source
  let A := Y∩π ⁻¹' f.source
  have XA : x∈A := ⟨X,Q⟩
  have ez : z∈e.target := e.map_source P
  have eS : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) STModel ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt (e.open_target.mem_nhds ez)
  have P0 : e.symm z=x := e.left_inv P
  have ps : ContMDiffAt STModel STModel ∞ π (e.symm z) := by
    rw [P0]
    exact PS.contMDiffAt (Yo.mem_nhds X)
  have fs : ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ f (π (e.symm z)) := by
    rw [P0]
    exact contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using Q)
  have gs : ContDiffAt ℝ ∞ g z := contMDiffAt_iff_contDiffAt.mp (fs.comp z (ps.comp z eS))
  have gd : HasFDerivAt g L.toContinuousLinearMap z := J
  let E₀ := gs.toOpenPartialHomeomorph g gd (by simp)
  have zE : z∈E₀.source := gs.mem_toOpenPartialHomeomorph_source gd (by simp)
  have eq0 (y : SpaceTimeModel) : E₀ y=g y := rfl
  let E₁ := e.trans (E₀.trans f.symm)
  have first : x∈E₁.source := by
    change x∈e.source∧e x∈E₀.source∧E₀ (e x)∈f.target
    refine ⟨P,zE,?_⟩
    rw [eq0]
    change f (π (e.symm (e x)))∈f.target
    rw [e.left_inv P]
    exact f.map_source Q
  let E := E₁.restrOpen A U
  have ES : E.source=E₁.source∩A := rfl
  refine ⟨E,by rw [ES]; exact ⟨first,XA⟩,?_ ,?_⟩
  · rw [ES]
    exact inter_subset_right.trans inter_subset_left
  · intro y Y'
    have E' : y∈E₁.source∩A := ES ▸ Y'
    change π y=f.symm (E₀ (e y))
    rw [eq0]
    change π y=f.symm (f (π (e.symm (e y))))
    have Ey : y∈e.source := E'.1.1
    rw [e.left_inv Ey,f.left_inv E'.2.2]

end
end EMClassification
#print axioms EMClassification.actualS1_true_native_jet_gives_a_genuine_local_physical_projection_inverse
