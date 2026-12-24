import TOD6_HORIZON_GENERATOR_CANONICAL_PHYSICAL_TUBE_DEFINITION_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_WRITTEN_R4

open Set Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem horizon_actual_exp_of_physical_launch_same_chart (p : M)
    {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hp : O ⊆ (extChartAt STModel p).target)
    {u : M × SpaceTimeModel} (hu : u.1 ∈ (extChartAt STModel p).source)
    (hA : phaseIn p u ∈ A.domain) :
    H.actualExpBase u ∈ (extChartAt STModel p).source ∧
      extChartAt STModel p (H.actualExpBase u) = A.exp (phaseIn p u) := by
  have he := H.actualExpBase_eq_written_launch p A hp hA
  have hw := H.actualExpBase_in_same_written_chart p A hp hA
  rw [phaseOut_in p hu] at he hw
  refine ⟨?_,hw⟩
  rw [he]
  apply (extChartAt STModel p).map_target
  apply hp
  rw [← A.unitArc_one hA]
  exact (A.unitArc_true hA 1 ⟨by norm_num,le_rfl⟩).1

/-- The actual original tube has both its written launches in a common
chart, with both starts obtained from the same physical γ, E and N.
The second launch takes the point reached by the first, not its center. -/
theorem horizon_original_actual_tube_exact_two_written_launches
    (γ : ℝ → M) (E₁ E₂ : ℝ → SpaceTimeModel)
    (N : ℝ → (ℝ × ℝ) → SpaceTimeModel) (s : ℝ) (b : ℝ × ℝ) (r : ℝ)
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hp : O ⊆ (extChartAt STModel p).target)
    (hs : γ s ∈ (extChartAt STModel p).source) :
    let u := phaseIn p (γ s,b.1 • E₁ s+b.2 • E₂ s)
    let x := H.horizonOriginalCentralPhysicalDisk γ E₁ E₂ s b
    let W := chartForward p x (r • N s b)
    u ∈ A.domain → (A.exp u,W) ∈ A.domain →
      extChartAt STModel p (H.horizonOriginalActualPhysicalTube γ E₁ E₂ N (s,(b,r))) =
        A.exp (A.exp u,W) := by
  dsimp only
  intro hA hB
  let u := phaseIn p (γ s,b.1 • E₁ s+b.2 • E₂ s)
  let x := H.horizonOriginalCentralPhysicalDisk γ E₁ E₂ s b
  let W := chartForward p x (r • N s b)
  obtain ⟨hx,hX⟩ := H.horizon_actual_exp_of_physical_launch_same_chart p A hp hs hA
  change x ∈ _ at hx
  change extChartAt STModel p x = A.exp u at hX
  have hRead : phaseIn p (x,r • N s b) = (A.exp u,W) := Prod.ext hX rfl
  have hB' : phaseIn p (x,r • N s b) ∈ A.domain := hRead.symm ▸ hB
  have he := (H.horizon_actual_exp_of_physical_launch_same_chart p A hp (u:=(x,r • N s b)) hx hB').2
  rw [hRead] at he
  exact he

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_actual_exp_of_physical_launch_same_chart
#print axioms EMClassification.ClassificationInput.horizon_original_actual_tube_exact_two_written_launches