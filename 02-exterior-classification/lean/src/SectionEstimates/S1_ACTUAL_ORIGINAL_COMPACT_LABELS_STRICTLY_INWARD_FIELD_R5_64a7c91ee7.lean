import TOD4_TOD5_S1_ACTUAL_EVERY_ORIGINAL_LABEL_OWNS_A_REAL_PERSISTENT_INWARD_NATIVE_ROOM_R2
import TOD4_TOD5_S1_ACTUAL_SEPARATED_LABEL_CUTOFFS_GLUE_TRUE_COVARIANT_INWARD_VECTOR_READS_R3
import TOD4_TOD5_S1_ACTUAL_FINITE_LABEL_WEIGHTS_HAVE_SMOOTH_NATIVE_REPRESENTATIVES_ON_TRUE_OPEN_ROOMS
import TOD4_TOD5_S1_ACTUAL_FINITE_COVARIANT_INWARD_PARTITION_HAS_GENUINE_OPEN_SMOOTH_NATIVE_READS
import TOD4_TOD5_S1_ACTUAL_SAME_ORIGINAL_LABEL_TRANSFERS_INWARD_PHYSICAL_COLUMN_TO_EVERY_TRUE_RECEIVING_ROOM_R5

open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 2600000 in
/-- From the original compact labelled set alone, construct a
covariant smooth inward field on a true open label neighborhood.
It reads strictly inward in every chosen incident native room
of each original label, not only the rooms in the finite partition. -/
theorem ClassificationInput.actualS1_original_compact_label_carrier_has_one_true_smooth_covariant_inward_field
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ K : Set L,IsCompact K→
      ∃ (O : Set L) (V : (x : L)→TVec x.point),IsOpen O∧K⊆O ∧
        (∀ x∈O,∀ p : M,x.point∈(extChartAt STModel p).source→
          let e := extChartAt STModel p
          ∃ (A : SpaceTimeModel→SpaceTimeModel) (W : Set SpaceTimeModel),
            IsOpen W∧e x.point∈W∧ContDiffOn ℝ ∞ A W ∧
            (fun y : L=>chartForward p y.point (V y))=ᶠ[𝓝 x](fun y : L=>A (e y.point))) ∧
        ∀ x∈O,∀ y : L,∀ R : ActualS1OriginalInwardLabelRoom H y,x∈R.U→
          ∀ i,R.d i (extChartAt STModel y.point x.point)=0→
            0<fderiv ℝ (R.d i) (extChartAt STModel y.point x.point) (chartForward y.point x.point (V x)) := by
  classical
  intro L K Kc
  let π : L→M := fun x=>x.point
  have πc : Continuous π := OriginalExteriorSideGerm.point_continuous
  let I (k : K) := Classical.choice (H.actualS1_every_label_has_its_own_actual_persistent_inward_native_room k.val)
  choose U Uo kU UE using fun k : K=>
    H.actualS1_same_original_label_has_open_window_with_physically_embedded_projection k.val
  choose Q Qc Qcl kQ QU using fun k : K=>
    H.actualS1_original_proper_projection_supplies_closed_buffer_in_any_true_label_window
       k.val (U k∩(I k).U) ((Uo k).inter (I k).Uo) ⟨kU k,(I k).center⟩
  obtain ⟨O,J,w,Oo,KO,wread,mass,smooth⟩ :=
    H.actualS1_separated_compact_weights_have_smooth_representatives_on_actual_open_ambient_rooms π πc K Kc
      U Q Uo Qcl (fun k=>(QU k).trans inter_subset_left) kQ UE
  have room (i : K) (_ : i∈J) (x : L) (_ : x∈O) (X : x∈Q i) :
      π x∈(extChartAt STModel i.val.point).source := ((I i).reads x ((QU i X).2)).1
  let p : K→M := fun k=>k.val.point
  let v : K→SpaceTimeModel := fun k=>(I k).u
  let V := fun x : L=>(∑ i∈J,w i x • chartBackward (p i) (π x) (v i):TVec (π x))
  have smoothV := H.actualS1_same_inward_finite_partition_has_actual_open_smooth_vector_representatives
    J π πc O Q Qcl w p v (fun i Ib=>(wread i Ib).2.1) smooth room
  have germs (i : K) (I : i∈J) (x : L) (X : x∈O) :
      ∃ b : M→ℝ,ContMDiffAt STModel 𝓘(ℝ) ∞ b (π x) ∧ w i=ᶠ[𝓝 x] b ∘ π := by
    obtain ⟨b,U,Uo,X,B,E⟩ := smooth i I x X
    exact ⟨b,B.contMDiffAt (Uo.mem_nhds X),E⟩
  obtain ⟨_,strict⟩ := H.actualS1_same_label_cutoffs_glue_covariant_original_inward_reads J π πc O Q
    Qcl w p v (fun i Ib=>(wread i Ib).2.1) germs room
    (fun x X i I' =>(wread i I').2.2 x X) mass
  refine ⟨O,V,Oo,KO,?_,?_⟩
  · intro x X q Q'
    exact smoothV x X q Q'
  · intro x X y R XR j Act
    let e := extChartAt STModel y.point
    let T := fderiv ℝ (R.d j) (e (π x))
    apply strict x X y.point T
    intro i Ib wi
    have S : x∈tsupport (w i) := subset_tsupport _ (show x∈support (w i) from wi.ne')
    have qi : x∈Q i := (wread i Ib).2.1 S
    have ri := (I i).reads x (QU i qi).2
    have rr := R.reads x XR
    have dNZ (j : Bool) (Z : R.d j (e (π x))=0) : fderiv ℝ (R.d j) (e (π x))≠0 := by
      intro E
      have H := (rr.2.2 j).2.2 Z
      rw [E,zero_apply] at H
      exact (not_le_of_gt R.η0) H
    have inward (a : Bool) (Z : (I i).d a (extChartAt STModel (p i) (π x))=0) :
        0<fderiv ℝ ((I i).d a) (extChartAt STModel (p i) (π x)) (v i) :=
      (I i).η0.trans_le ((ri.2.2 a).2.2 Z)
    exact H.actualS1_native_inward_column_remains_strict_in_any_room_of_the_same_original_label
      x (p i) y.point (I i).d R.d (v i) ri.1 rr.1 ri.2.1 rr.2.1
      (fun a=>(ri.2.2 a).2.1) (fun a=>((ri.2.2 a).1).differentiableAt (by simp))
      (fun a=>((rr.2.2 a).1).differentiableAt (by simp)) dNZ inward j Act

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_compact_label_carrier_has_one_true_smooth_covariant_inward_field
