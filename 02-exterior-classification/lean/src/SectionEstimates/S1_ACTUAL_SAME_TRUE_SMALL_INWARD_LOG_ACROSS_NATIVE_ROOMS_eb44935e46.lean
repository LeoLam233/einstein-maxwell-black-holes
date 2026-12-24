import TOD4_S1_ACTUAL_NATIVE_AUXILIARY_EXP_RADIAL_AVERAGE_SINGLE_SCALAR_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1600000 in
/-- If two true small coordinate displacements have exactly the
same physical base and endpoint, and their transported states lie
in the real receiving inverse room, they are the same tangent
vector. In particular, different smooth local extensions of the
inward inverse flow have one common physical displacement on the
actual copied side before the partition of unity is used. -/
theorem ClassificationInput.actualS1_same_small_inward_exponential_log_is_one_covariant_physical_displacement
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y)
    (O : Set M) (Oo : IsOpen O) (KT : ∀ y∈O,H.g y (V y) (V y)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (p q x : M) (P : x∈(extChartAt STModel p).source) (Q : x∈(extChartAt STModel q).source)
    {Op Oq : Set SpaceTimeModel} {zp zq : SpaceTimeModel}
    (A : ActualChartIVP (H.actualS1AuxiliaryWrittenMetric V p) Op zp)
    (B : ActualChartIVP (H.actualS1AuxiliaryWrittenMetric V q) Oq zq)
    (AP : Op⊆(extChartAt STModel p).target∩(extChartAt STModel p).symm ⁻¹' O)
    (BQ : Oq⊆(extChartAt STModel q).target∩(extChartAt STModel q).symm ⁻¹' O)
    (R : OpenPartialHomeomorph GeodesicState GeodesicState)
    (Rread : ∀ z,R z=(z.1,B.exp z))
    (u v : SpaceTimeModel) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    let J := H.actualS1NativeChartTangentEquiv P Q
    (e x,u)∈A.domain→(f x,J u)∈B.domain→(f x,v)∈B.domain→
    (f x,J u)∈R.source→(f x,v)∈R.source→
    e.symm (A.exp (e x,u))=f.symm (B.exp (f x,v)) →
    J u=v ∧ chartBackward p x u=chartBackward q x v := by
  intro e f J U U' V' R₁ R₂ endpoint
  have E := H.actualS1_auxiliary_written_exp_is_same_original_map_on_overlaps V O Oo KT VS p q
    A B AP BQ U U' (H.actualS1_rechart_receives_same_averaging_vector P Q u)
  have same : f.symm (B.exp (f x,J u))=f.symm (B.exp (f x,v)) := E.symm.trans endpoint
  have V₁ : B.exp (f x,J u)∈f.target := by
    have Z := B.unitArc_true U' 1 (right_mem_Icc.mpr (by norm_num : (-1:ℝ)≤1))
    rw [B.unitArc_one U'] at Z
    exact (BQ Z.1).1
  have V₂ : B.exp (f x,v)∈f.target := by
    have Z := B.unitArc_true V' 1 (right_mem_Icc.mpr (by norm_num : (-1:ℝ)≤1))
    rw [B.unitArc_one V'] at Z
    exact (BQ Z.1).1
  have Eq : R (f x,J u)=R (f x,v) := by
    rw [Rread,Rread]
    exact Prod.ext rfl (f.symm.injOn V₁ V₂ same)
  have JU := congrArg Prod.snd (R.injOn R₁ R₂ Eq)
  refine ⟨JU,?_⟩
  have D := H.rechart_deriv P Q (chartBackward p x u)
  rw [chartForward_backward p x P] at D
  change J u=chartForward q x (chartBackward p x u) at D
  have J' : v=chartForward q x (chartBackward p x u) := JU.symm.trans D
  rw [J',chartBackward_forward q x Q]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_small_inward_exponential_log_is_one_covariant_physical_displacement
