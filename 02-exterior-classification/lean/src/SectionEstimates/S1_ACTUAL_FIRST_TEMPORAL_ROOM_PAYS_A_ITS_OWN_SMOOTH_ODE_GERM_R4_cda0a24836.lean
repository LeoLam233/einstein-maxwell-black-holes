import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_ORIGINAL_TEMPORAL_WINDOW_PRODUCES_ITS_SAME_PHYSICAL_NORMALIZED_VERTICAL_R5
import TOD4_TOD5_S1_ACTUAL_TWO_TRUE_ORIGINAL_VERTICAL_ARCS_HAVE_THE_SAME_NORMALIZED_ODE_GERM_WHEN_THEIR_LABELS_MEET_R2

open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2600000 in
/-- One actual original temporal window pays the true signed
motion and the smooth normalized ODE room in which the whole
motion is read. Both come from the genuine future original
observer and that same exact temporal scalar. -/
theorem ClassificationInput.actualS1_one_original_temporal_window_pays_the_entire_local_native_vertical_room
    (H : ClassificationInput (M:=M) (S:=S))
    (π : X→M) (τ : X→ℝ) (V : (y : M)→TVec y)
    (A : OpenPartialHomeomorph X M) (p : M) (U : Set X)
    (Uo : IsOpen U) (US : U⊆A.source) (read : EqOn π A A.source)
    (src : MapsTo π U (extChartAt STModel p).source)
    (τS : ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘A.symm) (A '' U))
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (fut : ∀ x∈U,FutureTimelike H.g H.timeDirection (π x) (V (π x)))
    (x₀ : X) (X₀ : x₀∈U) :
    let e := extChartAt STModel p
    let g := coordTensor H.g p
    let a := H.actualS1AuxiliaryWrittenMetric V p
    let Vp := writtenTime V p
    (∀ x∈U,∀ u : SpaceTimeModel,chartB a (e (π x)) u u=1 →
      chartB g (e (π x)) u u≤0→chartB g (e (π x)) u (Vp (e (π x)))≤0→
      (1/2:ℝ)≤fderiv ℝ (τ∘A.symm∘e.symm) (e (π x)) u) →
    ∃ (R : ActualS1PhysicalTemporalNativeRoom π τ V) (W : Set X) (r : ℝ) (φ : X×ℝ→X),
      IsOpen W∧x₀∈W∧W⊆R.U∧R.U⊆U∧0<r∧ContinuousOn φ (W×ˢIcc (-r) r) ∧
      (∀ x∈W,φ (x,0)=x) ∧
      ∀ x∈W,∀ t∈Icc (-r) r,R.readsArc (fun s=>φ (x,s)) t ∧ τ (φ (x,t))=τ x+t ∧
        (t<0→Chronological H.g H.timeDirection (π (φ (x,t))) (π x))∧
        (0<t→Chronological H.g H.timeDirection (π x) (π (φ (x,t)))) := by
  intro e g a Vp margin
  obtain ⟨B,b,φ,Bo,xB,BU,b0,C,zero,run⟩ :=
    H.actualS1_true_original_temporal_window_constructs_its_own_physical_vertical
      π τ V A p U Uo US read src τS VS fut x₀ X₀ margin
  let F := A.trans (actualS1PhysicalOpenExtendedChart p)
  have FS : U⊆F.source := by
    intro x X
    refine ⟨US X,?_⟩
    change A x∈(extChartAt STModel p).source
    rw [←read (US X)]
    exact src X
  let L := F '' B
  have Lo : IsOpen L := F.isOpen_image_of_subset_source Bo (BU.trans FS)
  have rep (x : X) (X : x∈B) : F x=e (π x) := by
    change e (A x)=e (π x)
    rw [read (US (BU X))]
  have LT : L⊆e.target := by rintro _ ⟨x,X,rfl⟩; exact e.map_source (FS (BU X)).2
  have maps : MapsTo e.symm L (A '' U) := by
    rintro _ ⟨x,X,rfl⟩
    exact ⟨x,BU X,(e.left_inv (FS (BU X)).2).symm⟩
  let β := τ∘A.symm∘e.symm
  have βS : ContDiffOn ℝ ∞ β L := contMDiffOn_iff_contDiffOn.mp
    (τS.comp ((contMDiffOn_extChartAt_symm p).mono LT) maps)
  have Wd : ContDiffOn ℝ ∞ Vp L := fun z Z=>(VS p z (LT Z)).contDiffWithinAt
  have invpos (z : SpaceTimeModel) (Z : z∈L) : 0<(fderiv ℝ β z (Vp z))⁻¹ := by
    obtain ⟨x,X,rfl⟩ := Z
    have L' := (run x X 0 ⟨neg_nonpos.mpr b0.le,b0.le⟩).2.2.1
    rw [zero x X] at L'
    rw [rep x X]
    exact L'
  have Fd : ContDiffOn ℝ ∞ (fun z=>fderiv ℝ β z (Vp z)) L :=
    (βS.fderiv_of_isOpen Lo (m:=∞) (by simp)).clm_apply Wd
  have ZS : ContDiffOn ℝ ∞ (actualS1NativeTemporalVelocity τ V A p) L :=
    (Fd.inv (fun z Z=> (inv_pos.mp (invpos z Z)).ne')).smul Wd
  have inL (x : X) (X : x∈B) : e (π x)∈L := ⟨x,X,rep x X⟩
  let R : ActualS1PhysicalTemporalNativeRoom π τ V :=
    { A := A,p := p,U := B,openU := Bo,inA := BU.trans US,physical := read,
      inChart := fun x X=>src (BU X),
      temporalD := fun x X=> (βS.contDiffAt (Lo.mem_nhds (inL x X))).differentiableAt (by simp),
      velS := fun x X=>((ZS.contDiffAt (Lo.mem_nhds (inL x X))).of_le (by simp)) }
  let D := (B×ˢIoo (-b) b)∩φ ⁻¹' B
  have Do : IsOpen D := (C.mono (fun _ P=>⟨P.1,Ioo_subset_Icc_self P.2⟩)).isOpen_inter_preimage
    (Bo.prod isOpen_Ioo) Bo
  have Xd : (x₀,(0:ℝ))∈D := ⟨⟨xB,neg_lt_zero.mpr b0,b0⟩,by
    change φ (x₀,0)∈B
    rw [zero x₀ xB]
    exact xB⟩
  obtain ⟨O,On,I,In,J⟩ := mem_nhds_prod_iff.mp (Do.mem_nhds Xd)
  obtain ⟨W,WO,Wo,xW⟩ := _root_.mem_nhds_iff.mp On
  obtain ⟨r,r0,rI⟩ := Metric.nhds_basis_closedBall.mem_iff.mp In
  have room (x : X) (X : x∈W) (t : ℝ) (T : t∈Icc (-r) r) : (x,t)∈D := by
    refine J ⟨WO X,rI ?_⟩
    simpa only [mem_closedBall,Real.dist_eq,sub_zero,abs_le,mem_Icc] using T
  have WB : W⊆B := fun x X=>(room x X 0 ⟨neg_nonpos.mpr r0.le,r0.le⟩).1.1
  refine ⟨R,W,r,φ,Wo,xW,WB,BU,r0,C.mono (fun q Q=>?_),
    fun x X=>zero x (WB X),?_⟩
  · exact ⟨WB Q.1,Ioo_subset_Icc_self (room _ Q.1 _ Q.2).1.2⟩
  · intro x X t T
    have Y := room x X t T
    have old := run x (WB X) t (Ioo_subset_Icc_self Y.1.2)
    exact ⟨⟨Y.2,old.2.2.2.1⟩,old.2.1,old.2.2.2.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_one_original_temporal_window_pays_the_entire_local_native_vertical_room



