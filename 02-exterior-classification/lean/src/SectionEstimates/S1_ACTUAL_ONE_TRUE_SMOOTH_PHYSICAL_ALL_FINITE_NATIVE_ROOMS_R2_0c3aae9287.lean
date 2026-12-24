import TOD4_S1_ACTUAL_NATIVE_AUXILIARY_EXP_RADIAL_AVERAGE_SINGLE_SCALAR_R3
import TOD4_S1_ACTUAL_TEMPORAL_AUXILIARY_EXP_TRUE_JOINT_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2900000 in
/-- A globally written smooth physical displacement has one
auxiliary exponential on the union of its finite true native
rooms. Already proved physical exponential covariance, not an
average of endpoints in unrelated coordinate charts, glues
the local values. -/
theorem ClassificationInput.actualS1_finite_auxiliary_native_Exp_reads_one_smooth_physical_projection_for_the_same_vector
    (H : ClassificationInput (M:=M) (S:=S)) (V W : (y : M)→TVec y)
    (O : Set M) (Oo : IsOpen O) (KT : ∀ y∈O,H.g y (V y) (V y)<0)
    (VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)
    (WS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime W p) z)
    {I : Type*} (J : Finset I) (p : I→M) (O' : I→Set SpaceTimeModel)
    (U : I→Set M) (Uo : ∀ i∈J,IsOpen (U i))
    (A : (i : I)→ActualChartIVP (H.actualS1AuxiliaryWrittenMetric V (p i)) (O' i) (extChartAt STModel (p i) (p i)))
    (AO : ∀ i∈J,O' i⊆(extChartAt STModel (p i)).target∩(extChartAt STModel (p i)).symm ⁻¹' O)
    (AS : ∀ i∈J,∀ z∈(A i).U,ContDiffAt ℝ ∞ (A i).sol z)
    (D : ∀ i∈J,∀ x∈U i,x∈(extChartAt STModel (p i)).source ∧
      (extChartAt STModel (p i) x,chartForward (p i) x (W x))∈(A i).domain) :
    let Q := ⋃ i∈J,U i
    ∃ F : M→M,ContMDiffOn STModel STModel ∞ F Q ∧
      ∀ i∈J,EqOn F (fun x=>(extChartAt STModel (p i)).symm
        ((A i).exp (extChartAt STModel (p i) x,chartForward (p i) x (W x)))) (U i) := by
  classical
  intro Q
  let e (i : I) := extChartAt STModel (p i)
  let S (i : I) (x : M) : GeodesicState := (e i x,chartForward (p i) x (W x))
  let f (i : I) (x : M) := (e i).symm ((A i).exp (S i x))
  have agree (i : I) (Ii : i∈J) (j : I) (Jj : j∈J) (x : M) (X : x∈U i) (Y : x∈U j) :
      f i x=f j x := by
    let a := (D i Ii x X).1
    let b := (D j Jj x Y).1
    let L := H.actualS1NativeChartTangentEquiv a b
    have Jw : L (chartForward (p i) x (W x))=chartForward (p j) x (W x) :=
      H.rechart_deriv a b (W x)
    apply H.actualS1_auxiliary_written_exp_is_same_original_map_on_overlaps V O Oo KT VS (p i) (p j)
      (A i) (A j) (AO i Ii) (AO j Jj) (D i Ii x X).2 (D j Jj x Y).2
    convert H.actualS1_rechart_receives_same_averaging_vector a b (chartForward (p i) x (W x)) using 1
    rw [Jw]
  have sm (i : I) (I' : i∈J) : ContMDiffOn STModel STModel ∞ (f i) (U i) := by
    let N := e i '' U i
    let k (z : SpaceTimeModel) : GeodesicState := (z,writtenTime W (p i) z)
    have S' (x : M) (X : x∈U i) : k (e i x)=S i x := by
      change (e i x,chartForward (p i) ((e i).symm (e i x)) (W ((e i).symm (e i x))))=(e i x,chartForward (p i) x (W x))
      rw [(e i).left_inv (D i I' x X).1]
    have DS : MapsTo k N (A i).domain := by
      rintro _ ⟨x,X,rfl⟩
      rw [S' x X]
      exact (D i I' x X).2
    have NT : N⊆(e i).target := by
      rintro _ ⟨x,X,rfl⟩
      exact (e i).map_source (D i I' x X).1
    have K : ContDiffOn ℝ ∞ k N :=
      fun z Z=>(contDiffAt_id.prodMk (WS (p i) z (NT Z))).contDiffWithinAt
    have EX : ContDiffOn ℝ ∞ (A i).exp (A i).domain :=
      fun z Z=>((A i).actual_exp_contDiffAt_infty (AS i I') Z).contDiffWithinAt
    have ET : MapsTo ((A i).exp∘k) N (e i).target := by
      intro z Z
      have L := ((A i).unitArc_true (DS Z) 1 (right_mem_Icc.mpr (by norm_num : (-1:ℝ)≤1))).1
      rw [(A i).unitArc_one (DS Z)] at L
      exact (AO i I' L).1
    have ec : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ (e i) (U i) := by
      have D' : U i⊆(chartAt SpaceTimeModel (p i)).source := by
        intro x X
        simpa only [extChartAt_source] using (D i I' x X).1
      exact (contMDiffOn_extChartAt : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞
        (extChartAt STModel (p i)) (chartAt SpaceTimeModel (p i)).source).mono D'
    have df : ContMDiffOn STModel STModel ∞ ((e i).symm∘((A i).exp∘k)∘e i) (U i) :=
      (contMDiffOn_extChartAt_symm (p i)).comp
        ((contMDiffOn_iff_contDiffOn.mpr (EX.comp K DS)).comp ec (fun x X=>mem_image_of_mem (e i) X))
        (fun x X=>ET (mem_image_of_mem (e i) X))
    apply df.congr
    intro x X
    change f i x=(e i).symm ((A i).exp (k (e i x)))
    rw [S' x X]
  have cover (x : Q) : ∃ i∈J,x.val∈U i := by
    obtain ⟨i,A⟩ := mem_iUnion.mp x.property
    obtain ⟨I',X⟩ := mem_iUnion.mp A
    exact ⟨i,I',X⟩
  choose k kJ kU using cover
  let F (x : M) := if X : x∈Q then f (k ⟨x,X⟩) x else x
  have read (i : I) (I' : i∈J) (x : M) (X : x∈U i) : F x=f i x := by
    have X' : x∈Q := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨I',X⟩⟩
    dsimp [F]
    rw [dite_eq_left X']
    exact agree (k ⟨x,X'⟩) (kJ ⟨x,X'⟩) i I' x (kU ⟨x,X'⟩) X
  refine ⟨F,?_,fun i I' x X=>read i I' x X⟩
  intro x X
  let i := k ⟨x,X⟩
  have I' : i∈J := kJ ⟨x,X⟩
  have Y : x∈U i := kU ⟨x,X⟩
  have Ux := (Uo i I').mem_nhds Y
  have S := (sm i I').contMDiffAt Ux
  have E : F=ᶠ[𝓝 x] f i := ((Uo i I').eventually_mem Y).mono (fun y Y=>read i I' y Y)
  exact (S.congr_of_eventuallyEq E).contMDiffWithinAt

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_finite_auxiliary_native_Exp_reads_one_smooth_physical_projection_for_the_same_vector
