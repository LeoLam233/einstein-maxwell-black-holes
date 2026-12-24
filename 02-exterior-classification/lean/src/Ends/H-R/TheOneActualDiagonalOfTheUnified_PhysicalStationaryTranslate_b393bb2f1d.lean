import C30RSeatEndsEveryPartlyMissingOriginalFiniteComponentOfTheActualDegreeSectionOwnsOneUniformFourDimensionalNormalTubeWhoseEveryPositivePointIsInTheOriginalExteriorR2
import C30RSeatEndsThePhysicalStationaryTranslationOfOneActualNormalFibreIsUnaffectedByChangingItsOriginalSourceAndReceivingLocalReadersR2
open Filter Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def ActualSameTimedDiagonalOrbitReference {C:Type*}(H:ClassificationInput (M:=M) (S:=S))(P:ℝ→C→C)(f:Ω×C→M)(g:ℝ→C→ℝ)(ε:ℝ):Prop:=
  let D:=↥(Ioo (0:ℝ) ε)×C
  ∃(X:D→H.actualOutsideOpen)(j:ℝ→D→H.actualOutsideOpen)(b:D→OrbitSpace H.flow H.outside),
    (∀z:D,(X z).val=f ((z.1.val,z.1.val),z.2) ∧ b z=H.actualOrbitProjection (X z) ∧ j 0 z=X z) ∧
    (∀s z,(j s z).val=H.flow.eval s (X z).val ∧ H.actualOrbitProjection (j s z)=b z) ∧
    (∀s t z,(j (s+t) z).val=H.flow.eval s (j t z).val) ∧
    ∀s y,∀ᶠ r:ℝ in 𝓝 0,∀hr:r∈Ioo (0:ℝ) ε,
      (j s (⟨r,hr⟩,y)).val=f ((g s y*r,r/g s y),P s y) ∧
      H.actualOrbitProjection (j s (⟨r,hr⟩,y))=b (⟨r,hr⟩,y)

theorem the_unchanged_zero_time_diagonal_of_the_original_four_dimensional_tube_and_its_true_clock_give_a_single_material_orbit_reference_on_every_actual_positive_radius_and_every_label
    {C:Type*}(H:ClassificationInput (M:=M) (S:=S))(P:ℝ→C→C)(f:Ω×C→M)(g:ℝ→C→ℝ)(ε:ℝ)
    (inside:∀n:Ω,0<n.1→n.1<ε→0<n.2→n.2<ε→∀y,f (n,y)∈H.outside)
    (clock:∀s y,sameStationaryNormalFibre H.flow.eval P f s y (g s y)):
    ActualSameTimedDiagonalOrbitReference H P f g ε:=by
  let D:=↥(Ioo (0:ℝ) ε)×C
  let X:=fun z:D=>(⟨f ((z.1.val,z.1.val),z.2),inside _ z.1.property.1 z.1.property.2 z.1.property.1 z.1.property.2 z.2⟩:H.actualOutsideOpen)
  let j:=fun s (z:D)=>(⟨H.flow.eval s (X z).val,H.outside_stationary s (X z).property⟩:H.actualOutsideOpen)
  let b:=fun z:D=>H.actualOrbitProjection (X z)
  have same(s:ℝ)(z:D):H.actualOrbitProjection (j s z)=b z:=by
    symm
    exact Quotient.sound (show (orbitSetoid H.flow H.outside).r (X z) (j s z) from ⟨s,rfl⟩)
  refine ⟨X,j,b,fun z=>⟨rfl,rfl,Subtype.ext (H.flow.zero _)⟩,fun s z=>⟨rfl,same s z⟩,fun s t z=>H.flow.add s t _,?_⟩
  intro s y
  have diag:Tendsto (fun r:ℝ=>(r,r)) (𝓝 0) (𝓝 (0:Ω)):=tendsto_id.prodMk_nhds tendsto_id
  filter_upwards [diag.eventually (clock s y)] with r eq
  intro hr
  exact ⟨eq hr.1 hr.1,same s (⟨r,hr⟩,y)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_unchanged_zero_time_diagonal_of_the_original_four_dimensional_tube_and_its_true_clock_give_a_single_material_orbit_reference_on_every_actual_positive_radius_and_every_label
