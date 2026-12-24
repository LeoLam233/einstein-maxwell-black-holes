import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_PHASE_R3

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

theorem actualExpPhase_zero_launch (x : M) :
    H.actualExpPhase (x,0) = (x,0) := by
  apply H.actualExpPhase_eq_of_true_flight
  let c : ℝ → M × SpaceTimeModel := fun _ => (x,0)
  refine ⟨zero_le_one,c,rfl,rfl,?_⟩
  intro t _
  refine ⟨continuousAt_const,?_⟩
  intro p _
  have hv : phaseIn p (c t) = (extChartAt STModel p x,0) := by
    change (extChartAt STModel p x,chartForward p x 0) = _
    rw [map_zero]
  change HasDerivAt (phaseIn p ∘ c)
    (geodesicField (coordTensor H.g p) (phaseIn p (c t))) t
  rw [hv,geodesicField_zero]
  exact hasDerivAt_const t (phaseIn p (x,0))

def horizonOriginalCentralPhysicalDisk
    (γ : ℝ → M) (E₁ E₂ : ℝ → SpaceTimeModel) (s : ℝ) (b : ℝ × ℝ) : M :=
  H.actualExpBase (γ s,b.1 • E₁ s+b.2 • E₂ s)

def horizonOriginalActualPhysicalTube
    (γ : ℝ → M) (E₁ E₂ : ℝ → SpaceTimeModel)
    (N : ℝ → (ℝ × ℝ) → SpaceTimeModel) (q : ℝ × ((ℝ × ℝ) × ℝ)) : M :=
  H.actualExpBase (H.horizonOriginalCentralPhysicalDisk γ E₁ E₂ q.1 q.2.1,
    q.2.2 • N q.1 q.2.1)

theorem horizon_original_actual_tube_central_axis
    (γ : ℝ → M) (E₁ E₂ : ℝ → SpaceTimeModel)
    (N : ℝ → (ℝ × ℝ) → SpaceTimeModel) (s : ℝ) :
    H.horizonOriginalActualPhysicalTube γ E₁ E₂ N (s,(0,0)) = γ s := by
  have h (p : M) : H.actualExpBase (p,0) = p :=
    congrArg Prod.fst (H.actualExpPhase_zero_launch p)
  simp only [horizonOriginalActualPhysicalTube,horizonOriginalCentralPhysicalDisk,
    Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero,h]

theorem horizon_original_actual_tube_zero_height
    (γ : ℝ → M) (E₁ E₂ : ℝ → SpaceTimeModel)
    (N : ℝ → (ℝ × ℝ) → SpaceTimeModel) (s : ℝ) (b : ℝ × ℝ) :
    H.horizonOriginalActualPhysicalTube γ E₁ E₂ N (s,(b,0)) =
      H.horizonOriginalCentralPhysicalDisk γ E₁ E₂ s b := by
  have h (p : M) : H.actualExpBase (p,0) = p :=
    congrArg Prod.fst (H.actualExpPhase_zero_launch p)
  simp only [horizonOriginalActualPhysicalTube,zero_smul,h]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualExpPhase_zero_launch
#print axioms EMClassification.ClassificationInput.horizon_original_actual_tube_central_axis
#print axioms EMClassification.ClassificationInput.horizon_original_actual_tube_zero_height