import TOD4_TOD5_S1_ACTUAL_FINITE_ORIGINAL_INWARD_FLOW_ROOMS_EMBED_THE_SAME_COMPACT_LABEL_CARRIER_INSIDE_D_R6
import TOD4_TOD5_S1_ACTUAL_FINITE_TRUE_INWARD_FLOW_BOXES_PASTE_ONE_JOINT_LABELLED_MOTION_R4

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 4500000 in
/-- Paste the same original local motions simultaneously in the
unrescaled clock. Every strictly positive early snapshot embeds
the original compact labelled carrier, so the common time may
still be decreased to meet any true open diagonal constraint
without rebuilding the local fields or their signs. -/
theorem ClassificationInput.actualS1_same_original_finite_inward_rooms_construct_joint_motion_and_all_positive_early_copies
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (O K : Set L) (v : (x : L)→TVec x.point) (_Kc : IsCompact K)
      (R : (x : K)→ActualS1CompactInwardODELaunchRoom H O v x.val),
      (∀ x∈O,∀ p : M,x.point∈(extChartAt STModel p).source→
        let e := extChartAt STModel p
        ∃ A : SpaceTimeModel→SpaceTimeModel,ContDiffAt ℝ 1 A (e x.point) ∧
          (fun y : L=>chartForward p y.point (v y))=ᶠ[𝓝 x](fun y : L=>A (e y.point))) →
      ∃ (r : ℝ) (r0 : 0<r) (J : Finset K) (B : ∀ j∈J,r<(R j).r) (b : K×Icc (0:ℝ) r→L),
        Continuous b ∧ (K⊆⋃ j∈J,interior (R j).K) ∧
        (∀ x,b (x,⟨0,le_rfl,r0.le⟩)=x.val) ∧
        (∀ (s : Icc (0:ℝ) r),0<s.val→
          (∀ x,(b (x,s)).point∈H.outside) ∧ IsClosedEmbedding (fun x=>(b (x,s)).point)) ∧
        ∀ (j : K) (J' : j∈J) (x : K) (X : x.val∈interior (R j).K) (t : Icc (0:ℝ) r),
          b (x,t)=(R j).b (⟨x.val,interior_subset X⟩,⟨t.val,t.property.1,t.property.2.trans (B j J').le⟩) := by
  classical
  intro L O K v Kc R smooth
  let U (j : K) := interior (R j).K
  let W (j : K) : Set K := Subtype.val ⁻¹' U j
  have cov : K⊆⋃ j : K,U j := fun x X=>mem_iUnion.mpr ⟨⟨x,X⟩,(R ⟨x,X⟩).center⟩
  obtain ⟨J,cover⟩ := Kc.elim_finite_subcover U (fun _=>isOpen_interior) cov
  have picked (x : K) : ∃ j∈J,x∈W j := by
    obtain ⟨j,H⟩ := mem_iUnion.mp (cover x.property)
    obtain ⟨I,X⟩ := mem_iUnion.mp H
    exact ⟨j,I,X⟩
  let s (j : K) := (R j).r/2
  have s0 (j : K) : 0<s j := half_pos (R j).r0
  have sr (j : K) : s j<(R j).r := half_lt_self (R j).r0
  let n (j : K) (t : Icc (0:ℝ) (s j)) : Icc (0:ℝ) (R j).r :=
    ⟨t.val,t.property.1,t.property.2.trans (sr j).le⟩
  let l (j : K) (x : K) (X : x∈W j) : (R j).K := ⟨x.val,interior_subset X⟩
  let a (j : K) (w : K×Icc (0:ℝ) (s j)) : L :=
    if X : w.1∈W j then (R j).b (l j w.1 X,n j w.2) else w.1.val
  have asame (j : K) (x : K) (X : x∈W j) (t : Icc (0:ℝ) (s j)) :
      a j (x,t)=(R j).b (l j x X,n j t) := dite_eq_left X
  have ac (j : K) (_ : j∈J) : ContinuousOn (a j) (Prod.fst ⁻¹' W j) := by
    let A : Set (K×Icc (0:ℝ) (s j)) := Prod.fst ⁻¹' W j
    let c : A→(R j).K×Icc (0:ℝ) (R j).r :=
      fun w=>(l j w.val.1 w.property,n j w.val.2)
    have cC : Continuous c :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    have C : (fun w : A=>a j w.val)=(R j).b∘c := by
      funext w
      exact asame j w.val.1 w.property w.val.2
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun w : A=>a j w.val)
    rw [C]
    exact (R j).bc.comp cC
  have agree (j : K) (_ : j∈J) (k : K) (_ : k∈J) (x : K) (X : x∈W j∩W k)
      (t : ℝ) (T : t∈Icc 0 (s j)) (T' : t∈Icc 0 (s k)) :
      a j (x,⟨t,T⟩)=a k (x,⟨t,T'⟩) := by
    rw [asame j x X.1,asame k x X.2]
    let y := l j x X.1
    let z := l k x X.2
    let P := (R j).P y
    let Q := (R k).P z
    let tj := n j ⟨t,T⟩
    let tk := n k ⟨t,T'⟩
    change (R j).b (y,tj)=(R k).b (z,tk)
    rw [←(R j).same y tj,←(R k).same z tk]
    change P.b tj=Q.b tk
    rcases lt_or_eq_of_le T.1 with T0|T0
    · have V : t∈Ioo (0:ℝ) (min (R j).r (R k).r) :=
        ⟨T0,lt_min (T.2.trans_lt (sr j)) (T'.2.trans_lt (sr k))⟩
      have E := (P.actualS1_two_original_inward_paths_are_unique_and_read_back_on_their_shared_positive_time Q smooth).1 rfl V
      have EP : (P.b tj).point=(Q.b tk).point := (P.read tj).trans (E.trans (Q.read tk).symm)
      apply original_exterior_side_germs_eq_on_point_and_filter (P.b tj) (Q.b tk) EP
      rw [original_exterior_interior_all_label_filters_are_actual_nhds H.outside _ ((P.kept tj).2 T0),
        original_exterior_interior_all_label_filters_are_actual_nhds H.outside _ ((Q.kept tk).2 T0),EP]
    · have J0 : tj=⟨0,le_rfl,P.r0.le⟩ := Subtype.ext T0.symm
      have K0 : tk=⟨0,le_rfl,Q.r0.le⟩ := Subtype.ext T0.symm
      rw [J0,K0,P.initial,Q.initial]
  obtain ⟨r,r0,B,b,bc,read⟩ := actualS1_finite_inward_labelled_flow_rooms_paste_after_one_common_time
    J W (fun _ _=>isOpen_interior.preimage continuous_subtype_val) picked s (fun j _=>s0 j) a ac agree
  have Br (j : K) (I : j∈J) : r<(R j).r := (B j I).trans_lt (sr j)
  have localRead (j : K) (I : j∈J) (x : K) (X : x∈W j) (t : Icc (0:ℝ) r) :
      b (x,t)=(R j).b (l j x X,⟨t.val,t.property.1,t.property.2.trans (Br j I).le⟩) :=
    (read j I x X t).trans (asame j x X ⟨t.val,t.property.1,t.property.2.trans (B j I)⟩)
  have init (x : K) : b (x,⟨0,le_rfl,r0.le⟩)=x.val := by
    obtain ⟨j,I,X⟩ := picked x
    rw [localRead j I x X]
    exact ((R j).same (l j x X) _).symm.trans ((R j).P (l j x X)).initial
  refine ⟨r,r0,J,Br,b,bc,cover,init,?_,localRead⟩
  intro t T
  let z (x : K) := (b (x,t)).point
  have zc : Continuous z := OriginalExteriorSideGerm.point_continuous.comp (bc.comp (continuous_id.prodMk continuous_const))
  have keep (x : K) : z x∈H.outside := by
    obtain ⟨j,I,X⟩ := picked x
    let u := l j x X
    let tj : Icc (0:ℝ) (R j).r := ⟨t.val,t.property.1,t.property.2.trans (Br j I).le⟩
    change (b (x,t)).point∈H.outside
    rw [localRead j I x X,←(R j).same u tj]
    exact (((R j).P u).kept tj).2 T
  have inj : Injective z := by
    intro x y E
    obtain ⟨j,I,X⟩ := picked x
    obtain ⟨k,K',Y⟩ := picked y
    let u := l j x X
    let v := l k y Y
    let tj : Icc (0:ℝ) (R j).r := ⟨t.val,t.property.1,t.property.2.trans (Br j I).le⟩
    let tk : Icc (0:ℝ) (R k).r := ⟨t.val,t.property.1,t.property.2.trans (Br k K').le⟩
    change (b (x,t)).point=(b (y,t)).point at E
    rw [localRead j I x X,localRead k K' y Y,←(R j).same u tj,←(R k).same v tk,
      ((R j).P u).read tj,((R k).P v).read tk] at E
    exact Subtype.ext ((((R j).P u).actualS1_two_original_inward_paths_are_unique_and_read_back_on_their_shared_positive_time
      ((R k).P v) smooth).2 t.val ⟨T,lt_min (t.property.2.trans_lt (Br j I)) (t.property.2.trans_lt (Br k K'))⟩ E)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  exact ⟨keep,zc.isClosedEmbedding inj⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_original_finite_inward_rooms_construct_joint_motion_and_all_positive_early_copies
