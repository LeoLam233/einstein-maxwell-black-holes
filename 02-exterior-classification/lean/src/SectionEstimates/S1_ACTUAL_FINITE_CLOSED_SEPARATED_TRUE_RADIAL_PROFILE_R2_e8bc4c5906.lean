import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_AUXILIARY_EXP_SUPPORT_RADIUS_PRESERVES_ANY_COMPACT_PHYSICAL_ROOM
import TOD4_TOD5_S1_ACTUAL_SAME_SOURCE_OVERLAP_FORCES_AGREEMENT_OF_TRUE_LOCAL_PROJECTION_INVERSES

open Set Filter Function Metric Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 Tod3.StationaryRicci
noncomputable section
variable {M S X ι : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1700000 in
/-- Choose one radial profile only after shrinking its actual support
inside all closed overlaps of the finite separated atlas. A true
overlap, including a one-room self overlap, has a compact source,
so the auxiliary exponential stays in one genuine common image.
Room pairs over the same event but with different labels play no role. -/
theorem ClassificationInput.actualS1_one_true_radial_profile_fits_all_closed_source_overlaps
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (π : X→M) (πc : Continuous π) (J : Finset ι)
    (E : ι→OpenPartialHomeomorph X M) (EP : ∀ i∈J,EqOn π (E i) (E i).source)
    (p : ι→M) (R : (i : ι)→ActualS1AuxiliaryBorelRoom H V O (p i)) (U : ι→Set X)
    (Uc : ∀ i∈J,IsCompact (closure (U i)))
    (UR : ∀ i∈J,closure (U i)⊆(E i).source∩π ⁻¹' (R i).ambient)
    (σ : ι→ℝ) (σ0 : ∀ i∈J,0<σ i) :
    ∃ ψ : ℝ→ℝ,ContDiff ℝ ∞ ψ ∧ (∀ t,0≤ψ t) ∧ ψ 0=1 ∧
      (∀ i∈J,let G := H.actualS1AuxiliaryWrittenMetric V (p i)
        let ρ := actualS1MetricRadialDensity G ψ
        ContDiffOn ℝ ∞ ρ ((actualS1AuxiliaryNativeTube (p i) O)×ˢuniv) ∧
        ∀ z∈(R i).K,
          (∀ v : SpaceTimeModel,(R i).δ<‖v‖→ρ (z,v)=0) ∧
          (∀ v : SpaceTimeModel,σ i<‖v‖→ρ (z,v)=0) ∧
          (∀ v : SpaceTimeModel,ρ (z,v)≠0→(z,v)∈(R i).A.domain) ∧
          Integrable (fun v=>ρ (z,v)) volume ∧ 0<(R i).mass ψ z) ∧
      (∀ i∈J,∀ j∈J,∀ x∈closure (U i)∩closure (U j),∀ v : SpaceTimeModel,
        let e := extChartAt STModel (p i)
        actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V (p i)) ψ (e (π x),v)≠0 →
          e.symm ((R i).A.exp (e (π x),v))∈π '' ((E i).source∩(E j).source)) := by
  classical
  let W (i j : ι) := closure (U i)∩closure (U j)
  let e (i : ι) := extChartAt STModel (p i)
  let Z (i j : ι) := π '' ((E i).source∩(E j).source)
  have zo (i j : ι) (I : i∈J) : IsOpen (Z i j) := by
    have E' : Z i j=(E i) '' ((E i).source∩(E j).source) := by
      ext y
      constructor <;> rintro ⟨x,X,rfl⟩
      · exact ⟨x,X,(EP i I X.1).symm⟩
      · exact ⟨x,X,EP i I X.1⟩
    rw [E']
    exact (E i).isOpen_image_of_subset_source ((E i).open_source.inter (E j).open_source) inter_subset_left
  let L (i j : ι) := e i '' (π '' W i j)
  have source (i j : ι) (I : i∈J) : π '' W i j⊆(e i).source := by
    rintro _ ⟨x,X,rfl⟩
    exact (UR i I X.1).2.1
  have c (i j : ι) (I : i∈J) : IsCompact (L i j) := by
    apply (((Uc i I).inter_right isClosed_closure).image πc).image_of_continuousOn
    exact (continuousOn_extChartAt (p i)).mono (source i j I)
  have LK (i j : ι) (I : i∈J) : L i j⊆(R i).K := by
    rintro _ ⟨_,⟨x,X,rfl⟩,rfl⟩
    exact (R i).UK (UR i I X.1).2.2
  have into (i j : ι) (I : i∈J) (J' : j∈J) : MapsTo (e i).symm (L i j) (Z i j) := by
    rintro _ ⟨_,⟨x,X,rfl⟩,rfl⟩
    rw [(e i).left_inv (UR i I X.1).2.1]
    exact ⟨x,⟨(UR i I X.1).1,(UR j J' X.2).1⟩,rfl⟩
  let P := J ×ˢ J
  have each (a : {a : ι×ι // a∈P}) : ∃ ε>0,∀ z∈L a.val.1 a.val.2,∀ v : SpaceTimeModel,‖v‖≤ε →
      (e a.val.1).symm ((R a.val.1).A.exp (z,v))∈Z a.val.1 a.val.2 := by
    obtain ⟨I,J'⟩ := Finset.mem_product.mp a.property
    obtain ⟨ε,ε0,pay⟩ := H.actualS1_true_auxiliary_exp_preserves_compact_native_room_for_one_radius V O Oo KT VS
      (p a.val.1) (R a.val.1) _ (c _ _ I) (LK _ _ I) _ (zo _ _ I) (into _ _ I J')
    exact ⟨ε,ε0,fun z A v B=>(pay z A v B).2⟩
  choose ε ε0 pay using each
  have bd (F : Finset {a : ι×ι // a∈P}) : ∃ η>0,∀ a∈F,η≤ε a := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | insert a F N ih =>
      obtain ⟨η,η0,T⟩ := ih
      refine ⟨min η (ε a),lt_min η0 (ε0 a),?_⟩
      intro b B
      rcases Finset.mem_insert.mp B with rfl|B
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (T b B)
  obtain ⟨η,η0,B⟩ := bd Finset.univ
  let G (i : ι) := H.actualS1AuxiliaryWrittenMetric V (p i)
  let T (i : ι) := actualS1AuxiliaryNativeTube (p i) O
  let r (i : ι) := min (min η (R i).δ) (σ i)
  have reg (i : ι) := H.actualS1_auxiliary_written_metric_has_native_regular_connection V (p i) O Oo KT VS
  obtain ⟨ψ,ψS,ψ0,ψz,den⟩ := actualS1_finite_native_rooms_one_radial_bump J G T
    (fun i=>(R i).K) r (fun i I=>lt_min (lt_min η0 (R i).δpos) (σ0 i I)) (fun i _=>(reg i).1)
    (fun i _=>(R i).Kc) (fun i _=>(R i).Ktube) (fun i _=>(reg i).2.1)
    (fun i _ z Z=>((reg i).2.2.1 z Z).2.1)
    (fun i _=>(actual_chartMetricCLM_smooth _ _ (reg i).2.1).continuousOn)
    (fun i _=>(reg i).2.2.2.1)
  refine ⟨ψ,ψS,ψ0,ψz,?_,?_⟩
  · intro i I g ρ
    refine ⟨(den i I).1,fun z Z=>?_⟩
    obtain ⟨D,H,H'⟩ := (den i I).2 z Z
    have rδ : r i≤(R i).δ := (min_le_left _ _).trans (min_le_right _ _)
    have rσ : r i≤σ i := min_le_right _ _
    exact ⟨fun v Q=>D v (rδ.trans_lt Q),fun v Q=>D v (rσ.trans_lt Q),
      fun v N=>(R i).domain z Z v
        ((le_of_not_gt (fun q=>N (D v q))).trans rδ),H,H'⟩
  · intro i I j Q x X v ei V'
    let a : {a : ι×ι // a∈P} := ⟨(i,j),Finset.mem_product.mpr ⟨I,Q⟩⟩
    have L' : ei (π x)∈L i j := ⟨π x,⟨x,X,rfl⟩,rfl⟩
    have D := ((den i I).2 _ (LK _ _ I L')).1 v
    have T' : ‖v‖≤r i := le_of_not_gt fun N=>V' (D N)
    exact pay a _ L' v (((T'.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (B a (Finset.mem_univ _)))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_one_true_radial_profile_fits_all_closed_source_overlaps
