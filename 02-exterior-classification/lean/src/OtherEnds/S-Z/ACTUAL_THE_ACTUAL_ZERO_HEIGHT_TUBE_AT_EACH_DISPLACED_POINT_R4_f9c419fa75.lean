import TOD6_HORIZON_GENERATOR_CANONICAL_TUBE_PARAMETER_COLUMNS_R2
import TOD6_OTHER_END_ACTUAL_AT_EVERY_DISPLACED_FIRST_DISK_POINT_THE_ZERO_HEIGHT_SECOND_EXPONENTIAL_HAS_THE_TRUE_CANONICAL_TRANSVERSE_HEIGHT_COLUMN_AND_THE_TIME_COLUMN_OF_THAT_SAME_FIRST_DISK_R4
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_displaced_zero_height_tube_columns_give_the_same_physical_clock_multiple_and_unit_cross_pair
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (γ:ℝ→M) (L W:(q:M)→TVec q)
    (E:Fin 2→ℝ→SpaceTimeModel) (b:ℝ×ℝ) (s c:ℝ) :
    let e:=extChartAt STModel p
    let F:=H.originalMarkedOrbitDisk γ E b
    let Ψ:=H.originalMarkedOrbitTube γ L W E
    let z:OriginalGeneratorTubeParameters:=(0,(b,s))
    let k:=H.originalMarkedOrbitRadial γ L E (b,s)
    let n:=H.originalMarkedOrbitTransverse γ L W E (b,s)
    let K:=chartForward p (F s) k
    let n₀:OriginalGeneratorTubeParameters:=(1,(0,0))
    let t₀:OriginalGeneratorTubeParameters:=(0,(0,1))
    F s∈e.source → DifferentiableAt ℝ (e ∘ Ψ) z → MDifferentiableAt RModel STModel F s →
    mfderiv RModel STModel F s (1:ℝ)=c • k → H.g (F s) k n=1 →
      Ψ z=F s ∧ fderiv ℝ (e ∘ Ψ) z t₀=c • K ∧
        chartB (coordTensor H.g p) (e (Ψ z)) (fderiv ℝ (e ∘ Ψ) z n₀) K=1 := by
  dsimp only
  intro hs hΨ hF hPrice hPair
  let e:=extChartAt STModel p
  let F:=H.originalMarkedOrbitDisk γ E b
  let Ψ:=H.originalMarkedOrbitTube γ L W E
  let z:OriginalGeneratorTubeParameters:=(0,(b,s))
  let k:=H.originalMarkedOrbitRadial γ L E (b,s)
  let n:=H.originalMarkedOrbitTransverse γ L W E (b,s)
  let K:=chartForward p (F s) k
  let n₀:OriginalGeneratorTubeParameters:=(1,(0,0))
  let t₀:OriginalGeneratorTubeParameters:=(0,(0,1))
  have he:MDifferentiableAt STModel STModel e (F s):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using hs)
  have hd:DifferentiableAt ℝ (e ∘ F) s:=mdifferentiableAt_iff_differentiableAt.mp (he.comp s hF)
  have hRead:fderiv ℝ (e ∘ F) s (1:ℝ)=chartForward p (F s) (mfderiv RModel STModel F s (1:ℝ)):=by
    rw [←mfderiv_eq_fderiv,mfderiv_comp s he hF];rfl
  obtain ⟨hVal,hN,hT⟩:=H.other_end_actual_second_exponential_at_each_zero_height_point_reads_its_native_transverse_and_the_unmoved_first_disk_time_column
    p γ L W E b s hs hΨ
  have hTime:fderiv ℝ (e ∘ Ψ) z t₀=c • K:=calc
    _=fderiv ℝ (e ∘ F) s (1:ℝ):=hT.unique hd.hasFDerivAt.hasDerivAt
    _=chartForward p (F s) (c • k):=hRead.trans (congrArg (chartForward p (F s)) hPrice)
    _=_:=(chartForward p (F s)).map_smul _ _
  refine ⟨hVal,hTime,?_⟩
  change chartB (coordTensor H.g p) (e (Ψ z)) (fderiv ℝ (e ∘ Ψ) z n₀) K=1
  have hV:Ψ z=F s:=hVal
  have hN':fderiv ℝ (e ∘ Ψ) z n₀=chartForward p (F s) n:=hN
  rw [hV,hN',chartB_read_at_source H.g p (F s) hs]
  have h₁ : chartBackward p (F s) (chartForward p (F s) n)=n:=chartBackward_forward p (F s) hs n
  have h₂ : chartBackward p (F s) K=k:=chartBackward_forward p (F s) hs k
  exact (congrArg₂ (fun (u v:SpaceTimeModel) => H.g (F s) u v) h₁ h₂).trans (((actualMetric_symmetry H.g H.lorentz (F s)) n k).trans hPair)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_displaced_zero_height_tube_columns_give_the_same_physical_clock_multiple_and_unit_cross_pair
