import GEODESIC_ACTUAL_LIFTED_RADIAL_PIECE_R2
import GEODESIC_ACTUAL_AF_SPHERE_COEFFICIENT_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}
  {a b : actualPathClassCover o}

/-- A global continuous cutoff height has the exact original
written null time jet whenever its germ agrees with the local
height. The argument reads the selected native curve in its own chart. -/
theorem other_end_actual_signed_germ_reads_same_null_time_jet
    (L : H.NormalLeg o a b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (f : M → ℝ) (ρ : SpaceTimeModel → ℝ)
    (hρ : DifferentiableAt ℝ ρ (extChartAt STModel (L.physical t) (L.physical t)))
    (hEq : f =ᶠ[𝓝 (L.physical t)] ρ ∘ extChartAt STModel (L.physical t)) :
    HasDerivAt (f ∘ H.coverPoint o ∘ L.lifted)
      (fderiv ℝ ρ (extChartAt STModel (L.physical t) (L.physical t))
        (velocity L.physical t)) t := by
  let p := L.physical t
  let e := extChartAt STModel p
  have hmd := (L.physical_jet t ht).1
  have hJ := (chronologyActualForwardChartJet L.physical p t hmd (mem_extChartAt_source p)).1
  have hv : chartForward p p (velocity L.physical t) = velocity L.physical t :=
    center_forward p _
  change HasDerivAt (e ∘ L.physical) (chartForward p p (velocity L.physical t)) t at hJ
  rw [hv] at hJ
  have hF := hρ.hasFDerivAt.comp_hasDerivAt t hJ
  have hx : ∀ᶠ z in 𝓝 t, L.path z ∈ L.D.O :=
    (L.arc_true.position_jet ht).continuousAt.eventually
      (L.D.openO.eventually_mem (L.arc_true t ht).1)
  have he' := hmd.continuousAt.tendsto.eventually hEq
  apply hF.congr_of_eventuallyEq
  filter_upwards [hx,he'] with z hz h
  change f (H.coverPoint o (L.lifted z)) = ρ (e (L.physical z))
  change f (L.physical z) = ρ (e (L.physical z)) at h
  rw [←h]
  exact congrArg f (L.D.project _ hz)

end ClassificationInput.NormalLeg
end
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.other_end_actual_signed_germ_reads_same_null_time_jet
