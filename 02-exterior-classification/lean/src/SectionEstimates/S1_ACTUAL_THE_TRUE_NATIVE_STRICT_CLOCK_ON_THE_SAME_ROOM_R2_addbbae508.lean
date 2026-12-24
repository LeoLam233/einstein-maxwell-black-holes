import TOD4_S1_ACTUAL_TRUE_CONORMAL_STRICT_ON_NEARBY_FUTURE_CONES_R3
import TOD4_TOD5_S1_ACTUAL_OLD_CUT_TRUE_VISIBLE_HEIGHT_SMOOTH_FUTURE_CONORMAL_R6
import TOD4_TOD5_S1_ACTUAL_TRUE_GLUED_OLD_AND_NEW_SIDES_FROM_LOCAL_STRICT_LEVELS_EXCLUDE_REVERSE_CROSSING_IN_THE_ORIGINAL_DOC_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2300000 in
/-- The physical coordinate differential of an actual strictly
spacelike defining function writes the original manifold
conormal which occurs in CausalIn. This works on the same
open chart room, so when sides glue there are no extra
global definitions or velocity assumptions at a join. -/
theorem ClassificationInput.actualS1_strict_native_conormal_is_the_original_manifold_local_clock_differential
    (H : ClassificationInput (M:=M) (S:=S)) (m : M)
    (Z : Set SpaceTimeModel) (Zo : IsOpen Z) (ZT : Z⊆(extChartAt STModel m).target)
    (d : SpaceTimeModel→ℝ) (dS : ContDiffOn ℝ 1 d Z) :
    let e := extChartAt STModel m
    let U := e.source∩e ⁻¹' Z
    (∀ z∈Z,∀ v,ChartCausal (coordTensor H.g m) (writtenTime H.timeDirection m) z v→0<fderiv ℝ d z v) →
    IsOpen U ∧ ContMDiffOn STModel RModel 1 (d∘e) U ∧
    ∀ x∈U,∀ v : TVec x,FutureCausal H.g H.timeDirection x v →
      (0:ℝ)<(mfderiv STModel RModel (d∘e) x v : ℝ) := by
  intro e U pos
  have Uo : IsOpen U := (continuousOn_extChartAt m).isOpen_inter_preimage
    (isOpen_extChartAt_source m) Zo
  have ES : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) 1 e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt (I:=STModel) (x:=m) (n:=1))
  have DS : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) RModel 1 d Z :=
    contMDiffOn_iff_contDiffOn.mpr dS
  refine ⟨Uo,DS.comp (ES.mono inter_subset_left) (fun _ X=>X.2),?_⟩
  intro x X v V
  have Y : e x∈Z := X.2
  have zT : e x∈e.target := ZT Y
  have ED : MDifferentiableAt STModel 𝓘(ℝ,SpaceTimeModel) e x :=
    (ES.contMDiffAt ((isOpen_extChartAt_source m).mem_nhds X.1)).mdifferentiableAt (by simp)
  have DD : MDifferentiableAt 𝓘(ℝ,SpaceTimeModel) RModel d (e x) :=
    (DS.contMDiffAt (Zo.mem_nhds Y)).mdifferentiableAt (by simp)
  let w := chartForward m x v
  have C : ChartCausal (coordTensor H.g m) (writtenTime H.timeDirection m) (e x) w := by
    have S : writtenTime H.timeDirection m (e x)=chartForward m x (H.timeDirection x) := by
      change chartForward m (e.symm (e x)) (H.timeDirection (e.symm (e x)))=_
      rw [e.left_inv X.1]
    constructor
    · rw [chartB_read_at_source H.g m x X.1]
      change H.g x (chartBackward m x (chartForward m x v)) (chartBackward m x (chartForward m x v))≤0
      simpa only [chartBackward_forward m x X.1] using V.1
    · rw [S,chartB_read_at_source H.g m x X.1]
      change H.g x (chartBackward m x (chartForward m x v))
        (chartBackward m x (chartForward m x (H.timeDirection x)))<0
      simpa only [chartBackward_forward m x X.1] using V.2
  have A := congrArg (fun F : TVec x→L[ℝ]ℝ=>F v) (mfderiv_comp x DD ED)
  change (mfderiv STModel RModel (d∘e) x v : ℝ) =
    (mfderiv 𝓘(ℝ,SpaceTimeModel) RModel d (e x) w : ℝ) at A
  rw [mfderiv_eq_fderiv] at A
  rw [A]
  exact pos (e x) Y w C

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_strict_native_conormal_is_the_original_manifold_local_clock_differential

