import TOD4_S1_ACTUAL_ORIGINAL_RADIAL_NORMALIZED_MEAN_AGREES_ON_PHYSICAL_CHARTS_R4
import TOD4_TOD5_S1_ACTUAL_SAME_SOURCE_OVERLAP_FORCES_AGREEMENT_OF_TRUE_LOCAL_PROJECTION_INVERSES

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 ClassificationInput
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1400000 in
/-- Two actual exponential regularizations of one separated rough value
agree whenever the nonzero samples land in their genuine common source
image. This condition uses the common source room, not a common event
alone; the two bounded scalar extensions need not coincide off it. -/
theorem ClassificationInput.actualS1_same_separated_rough_value_has_one_radial_mean_on_true_overlaps
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (p q : M) (A : ActualS1AuxiliaryBorelRoom H V O p) (B : ActualS1AuxiliaryBorelRoom H V O q)
    (π : X→M) (D : Set X) (h : D→ℝ) (E F : OpenPartialHomeomorph X M)
    (EP : EqOn π E E.source) (FP : EqOn π F F.source) (ED : E.source⊆D) (FD : F.source⊆D)
    (a b : M→ℝ)
    (RA : ∀ x : E.target,a x.val=h ⟨E.symm x.val,ED (E.map_target x.property)⟩)
    (RB : ∀ x : F.target,b x.val=h ⟨F.symm x.val,FD (F.map_target x.property)⟩)
    (x : X) (AX : π x∈A.ambient) (BX : π x∈B.ambient) (ψ : ℝ→ℝ)
    (dA : ∀ z∈A.K,∀ u : SpaceTimeModel,actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V p) ψ (z,u)≠0→(z,u)∈A.A.domain)
    (dB : ∀ z∈B.K,∀ u : SpaceTimeModel,actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V q) ψ (z,u)≠0→(z,u)∈B.A.domain)
    (supp : ∀ u : SpaceTimeModel,
      actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V q) ψ (extChartAt STModel q (π x),u)≠0→
      (extChartAt STModel q).symm (B.A.exp (extChartAt STModel q (π x),u))∈π '' (E.source∩F.source)) :
    B.average ψ b (extChartAt STModel q (π x))/B.mass ψ (extChartAt STModel q (π x)) =
      A.average ψ a (extChartAt STModel p (π x))/A.mass ψ (extChartAt STModel p (π x)) := by
  let f := extChartAt STModel q
  have eqv (y : M) (Y : y∈π '' (E.source∩F.source)) : a y=b y := by
    obtain ⟨z,Z,rfl⟩ := Y
    have e : E z=π z := (EP Z.1).symm
    have g : F z=π z := (FP Z.2).symm
    have er : π z∈E.target := e ▸ E.map_source Z.1
    have fr : π z∈F.target := g ▸ F.map_source Z.2
    have et : E.symm (π z)=z := e ▸ E.left_inv Z.1
    have ft : F.symm (π z)=z := g ▸ F.left_inv Z.2
    rw [RA ⟨π z,er⟩,RB ⟨π z,fr⟩]
    exact congrArg h (Subtype.ext (et.trans ft.symm))
  have L : B.average ψ b (f (π x))=B.average ψ a (f (π x)) := by
    apply integral_congr_ae
    filter_upwards with u
    by_cases U : actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V q) ψ (f (π x),u)=0
    · rw [U,zero_mul,zero_mul]
    · rw [eqv _ (supp u U)]
  rw [L]
  exact H.actualS1_two_true_native_rooms_give_identical_normalized_mean V O Oo KT VS p q A B
    (π x) AX BX ψ dA dB a

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_separated_rough_value_has_one_radial_mean_on_true_overlaps
