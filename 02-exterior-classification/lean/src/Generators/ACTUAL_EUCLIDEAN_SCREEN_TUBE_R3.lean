import TOD6_HORIZON_GENERATOR_CANONICAL_PHYSICAL_TUBE_DEFINITION_R2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Set Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

abbrev HorizonPhysicalScreen := EuclideanSpace ℝ (Fin 2)

/-- Write actual Euclidean screen labels as the two scalar slots of
the existing exponential formula. The max norm on a product is not
silently used as the screen's Euclidean length. -/
def horizonPhysicalScreenPair : HorizonPhysicalScreen →L[ℝ] ℝ × ℝ :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).prod
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)

theorem horizon_physical_screen_pair_apply (b : HorizonPhysicalScreen) :
    horizonPhysicalScreenPair b = (b 0,b 1) := rfl

theorem horizon_physical_screen_pair_injective : Injective horizonPhysicalScreenPair := by
  intro a b h
  change (a 0,a 1) = (b 0,b 1) at h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem horizon_physical_screen_pair_surjective : Surjective horizonPhysicalScreenPair := by
  rintro ⟨x,y⟩
  refine ⟨WithLp.toLp 2 ![x,y],?_⟩
  rfl

def horizonPhysicalScreenPairEquiv : HorizonPhysicalScreen ≃L[ℝ] ℝ × ℝ :=
  (LinearEquiv.ofBijective horizonPhysicalScreenPair.toLinearMap
    ⟨horizon_physical_screen_pair_injective,horizon_physical_screen_pair_surjective⟩).toContinuousLinearEquiv

theorem horizon_physical_screen_pair_equiv_apply (b : HorizonPhysicalScreen) :
    horizonPhysicalScreenPairEquiv b = horizonPhysicalScreenPair b := rfl

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

def horizonOriginalEuclideanCentralDisk
    (γ : ℝ → M) (E₁ E₂ : ℝ → SpaceTimeModel) (s : ℝ) (b : HorizonPhysicalScreen) : M :=
  H.horizonOriginalCentralPhysicalDisk γ E₁ E₂ s (horizonPhysicalScreenPair b)

def horizonOriginalEuclideanTube
    (γ : ℝ → M) (E₁ E₂ : ℝ → SpaceTimeModel)
    (N : ℝ → HorizonPhysicalScreen → SpaceTimeModel)
    (q : ℝ × (HorizonPhysicalScreen × ℝ)) : M :=
  H.actualExpBase (H.horizonOriginalEuclideanCentralDisk γ E₁ E₂ q.1 q.2.1,
    q.2.2 • N q.1 q.2.1)

theorem original_euclidean_tube_is_same_two_exponentials
    (γ : ℝ → M) (E₁ E₂ : ℝ → SpaceTimeModel)
    (N : ℝ → HorizonPhysicalScreen → SpaceTimeModel)
    (q : ℝ × (HorizonPhysicalScreen × ℝ)) :
    H.horizonOriginalEuclideanTube γ E₁ E₂ N q =
      H.horizonOriginalActualPhysicalTube γ E₁ E₂
        (fun s b => N s (horizonPhysicalScreenPairEquiv.symm b))
        (q.1,(horizonPhysicalScreenPairEquiv q.2.1,q.2.2)) := by
  unfold horizonOriginalEuclideanTube horizonOriginalActualPhysicalTube horizonOriginalEuclideanCentralDisk
  have h : horizonPhysicalScreenPairEquiv.symm (horizonPhysicalScreenPair q.2.1) = q.2.1 := by
    rw [← horizon_physical_screen_pair_equiv_apply,ContinuousLinearEquiv.symm_apply_apply]
  simp only [horizon_physical_screen_pair_equiv_apply,h]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.horizon_physical_screen_pair_injective
#print axioms EMClassification.horizon_physical_screen_pair_surjective
#print axioms EMClassification.ClassificationInput.original_euclidean_tube_is_same_two_exponentials
