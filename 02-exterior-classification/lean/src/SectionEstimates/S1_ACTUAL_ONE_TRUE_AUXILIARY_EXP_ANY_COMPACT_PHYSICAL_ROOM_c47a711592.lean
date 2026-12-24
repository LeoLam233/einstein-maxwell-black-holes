import TOD4_S1_ACTUAL_SAME_PHYSICAL_BOUNDED_LSC_VALUE_LOCAL_NORMALIZED_SMOOTHER_R3
import TOD4_S1_ACTUAL_AUXILIARY_GEODESIC_PHASE_RECHART_AND_SPRAY_R3
import TOD4_S1_ACTUAL_TEMPORAL_EXP_WHOLE_ZERO_SECTION
import Mathlib.Topology.MetricSpace.Thickening

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- For the very same auxiliary exponential of a Borel room, shrink
only the permitted tangent radii, not the underlying IVP. Every
sample over a compact set then stays in its prescribed real open
image room. The compact construction uses the whole zero section. -/
theorem ClassificationInput.actualS1_true_auxiliary_exp_preserves_compact_native_room_for_one_radius
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (p : M) (R : ActualS1AuxiliaryBorelRoom H V O p) (L : Set SpaceTimeModel) (Lc : IsCompact L)
    (LK : L⊆R.K) (Y : Set M) (Yo : IsOpen Y) (LY : MapsTo (extChartAt STModel p).symm L Y) :
    ∃ δ>0,∀ z∈L,∀ v : SpaceTimeModel,‖v‖≤δ →
      (z,v)∈R.A.domain ∧ (extChartAt STModel p).symm (R.A.exp (z,v))∈Y := by
  let e := extChartAt STModel p
  let W : Set SpaceTimeModel := e.target∩e.symm ⁻¹' Y
  have Wo : IsOpen W :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) Yo
  let D : Set GeodesicState := R.A.domain∩R.A.exp ⁻¹' W
  have C : ContinuousOn R.A.exp R.A.domain :=
    fun z Z=>(R.A.joint_regular Z).snd.continuousAt.continuousWithinAt
  have Do : IsOpen D := C.isOpen_inter_preimage R.A.domain_open Wo
  let i (z : SpaceTimeModel) : GeodesicState := (z,0)
  have ic : Continuous i := continuous_id.prodMk continuous_const
  have I : i '' L⊆D := by
    rintro _ ⟨z,Z,rfl⟩
    have P : (z,0)∈R.A.domain := R.domain z (LK Z) 0 (by simpa only [norm_zero] using R.δpos.le)
    have E := actualS1_auxiliary_exp_fixes_whole_native_zero_section R.A
      (H.actualS1_positive_auxiliary_written_spray_is_regular V O Oo KT VS p) z P
    refine ⟨P,?_⟩
    change R.A.exp (z,0)∈W
    rw [E]
    exact ⟨(R.Ktube (LK Z)).1,LY Z⟩
  obtain ⟨δ,δ0,Dc⟩ := (Lc.image ic).exists_cthickening_subset_open Do I
  refine ⟨δ,δ0,fun z Z v vn=>?_⟩
  have d : dist ((z,v):GeodesicState) (i z)≤δ := by
    change dist ((z,v):GeodesicState) (z,0)≤δ
    rw [Prod.dist_eq,dist_self,dist_zero_right,max_le_iff]
    exact ⟨δ0.le,vn⟩
  have H₀ : (z,v)∈D := Dc (mem_cthickening_of_dist_le _ _ δ (i '' L) ⟨z,Z,rfl⟩ d)
  exact ⟨H₀.1,H₀.2.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_auxiliary_exp_preserves_compact_native_room_for_one_radius
