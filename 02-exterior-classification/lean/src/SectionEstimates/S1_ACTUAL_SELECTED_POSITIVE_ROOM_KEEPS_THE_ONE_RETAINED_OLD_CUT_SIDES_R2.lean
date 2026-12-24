import TOD4_TOD5_S1_ACTUAL_VISIBLE_WEAK_GRAPH_REUSES_ONE_RETAINED_ORIGINAL_PAIR_OF_SIDES_R2
import TOD4_TOD5_S1_ACTUAL_NATIVE_VERTICAL_IS_TRUE_TIMELIKE_PIECE_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2700000 in
/-- Recover the weak height directly from the original old cut
on a genuine selected positive wedge room. The chart inverse is
the only read of the exterior, and all old-cut rooms measure the
same actual vertical derivative. -/
theorem ClassificationInput.actualS1_same_selected_positive_room_builds_weak_height_for_the_retained_original_sides
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (S0 : ActualS1RetainedOriginalSides H a)
    (q : M) (A : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel) (z : SpaceTimeModel)
    (B : Set SpaceModel) (U : Set (SpaceModel×ℝ))
    (lo hi : SpaceModel→ℝ) (L : ContinuousOn lo B) (R : ContinuousOn hi B)
    (Lr : ∀ x∈B,lo x≤hi x)
    (ends : ∀ x∈B,(x,lo x)∈U ∧ (x,hi x)∈U)
    (line : ∀ x s t,(x,s)∈U→(x,t)∈U→Icc s t⊆{u : ℝ | (x,u)∈U}) :
    let e := extChartAt STModel q
    let φ := fun y : ℝ×B=>z+A (y.1,y.2.val)
    (∀ x∈U,z+A (x.2,x.1)∈e.target) →
    (∀ x∈U,lo x.1<x.2→x.2<hi x.1→e.symm (z+A (x.2,x.1))∈H.outside) →
    (∀ x∈U,ChartTimelike (coordTensor H.g q) (writtenTime H.timeDirection q)
      (z+A (x.2,x.1)) (A (1,0))) →
    ∃ w : B→ℝ,Continuous w ∧ ∀ x : B,lo x.val≤w x ∧ w x≤hi x.val ∧
       ∀ t∈Ioo (lo x.val) (hi x.val),∃ b : H.outside,b.val=e.symm (φ (t,x)) ∧
         (b∈H.cutComponent a↔w x=t) ∧ (t<w x→b∈S0.past) ∧ (w x<t→b∈S0.future) := by
  classical
  intro e φ T D V
  let K := {y : ℝ×B | y.1∈Ioo (lo y.2.val) (hi y.2.val)}
  let r := fun y : ℝ×B=>if h : e.symm (φ y)∈H.outside then
    (⟨e.symm (φ y),h⟩ : H.outside) else a
  have inRoom (y : ℝ×B) (Y : y∈K) : (y.2.val,y.1)∈U :=
    line _ _ _ (ends _ y.2.property).1 (ends _ y.2.property).2 ⟨Y.1.le,Y.2.le⟩
  have read (y : ℝ×B) (Y : y∈K) : (r y).val=e.symm (φ y) := by
    unfold r
    rw [dite_eq_left (D _ (inRoom y Y) Y.1 Y.2)]
  have φC : Continuous φ := continuous_const.add
    (A.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have Tφ : MapsTo φ K e.target := fun y Y=>T _ (inRoom y Y)
  have projC : ContinuousOn (e.symm∘φ) K := (continuousOn_extChartAt_symm q).comp φC.continuousOn Tφ
  have rC : ContinuousOn r K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have C : Continuous (fun y : K=>e.symm (φ y.val)) := continuousOn_iff_continuous_domRestrict.mp projC
    have I (y : K) : e.symm (φ y.val)∈H.outside := D _ (inRoom y y.property) y.property.1 y.property.2
    exact (C.subtype_mk I).congr (fun y=>(Subtype.ext (read y y.property)).symm)
  have vel (x : B) (t : ℝ) (Wt : t∈Ioo (lo x.val) (hi x.val)) (_ : r (t,x)∈H.cutComponent a)
      (I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion))
      (X : (r (t,x)).val∈I.U) :
      ∃ v,HasDerivAt (fun s=>extChartAt STModel I.a (r (s,x)).val) v t ∧
        ChartCausal (coordTensor H.g I.a) (writtenTime H.timeDirection I.a)
          (extChartAt STModel I.a (r (t,x)).val) v := by
    let j := extChartAt STModel I.a
    let p := (r (t,x)).val
    let F := fun s : ℝ=>φ (s,x)
    let d := A (1,0)
    have pE : p∈e.source := by
      change (r (t,x)).val∈e.source
      rw [read _ Wt]
      exact e.map_target (Tφ Wt)
    have pJ : p∈j.source := I.dom X
    have E : e p=F t := by
      change e (r (t,x)).val=φ (t,x)
      rw [read _ Wt,e.right_inv (Tφ Wt)]
    have form (s : ℝ) : F s=(z+A (0,x.val))+s • d := by
      change z+A (s,x.val)=(z+A (0,x.val))+s • A (1,0)
      rw [add_assoc,←A.map_smul,←A.map_add]
      congr 2
      apply Prod.ext <;> simp
    have FD : HasDerivAt F d t := by
      have P := ((hasDerivAt_id t).smul_const d).const_add (z+A (0,x.val))
      simpa only [id_eq,one_smul,←form] using P
    let J := actualTransitionJacobian q I.a p
    have S : ContDiffAt ℝ 1 (j∘e.symm) (e p) :=
      (actualTransition_contDiffAt_two pE pJ).of_le (by norm_num)
    have DD : HasFDerivAt (j∘e.symm) J (F t) :=
      E ▸ (S.differentiableAt one_ne_zero).hasFDerivAt
    have D' := DD.comp_hasDerivAt t FD
    have germ : (fun s=>j (r (s,x)).val)=ᶠ[𝓝 t] (j∘e.symm)∘F := by
      filter_upwards [isOpen_Ioo.mem_nhds Wt] with s W
      exact congrArg j (read (s,x) W)
    have VV : ChartTimelike (coordTensor H.g q) (writtenTime H.timeDirection q) (e p) d := by
      rw [E]
      change ChartTimelike (coordTensor H.g q) (writtenTime H.timeDirection q)
        (z+A (t,x.val)) (A (1,0))
      exact V (x.val,t) (inRoom (t,x) Wt)
    have J' : HasDerivAt (fun s=>j (r (s,x)).val) (J d) t := D'.congr_of_eventuallyEq germ
    have HC : ChartCausal (coordTensor H.g q) (writtenTime H.timeDirection q) (e p) d := ⟨VV.1.le,VV.2⟩
    have JC : ChartCausal (coordTensor H.g I.a) (writtenTime H.timeDirection I.a) (j p) (J d) :=
      (actualS1_native_jacobian_transports_true_future_cone H.g H.timeDirection pE pJ d).mp HC
    exact ⟨J d,J',JC⟩
  have Lc : Continuous (fun x : B=>lo x.val) := continuousOn_iff_continuous_domRestrict.mp L
  have Rc : Continuous (fun x : B=>hi x.val) := continuousOn_iff_continuous_domRestrict.mp R
  obtain ⟨WC,W⟩ := H.actualS1_visible_physical_weak_graph_reads_one_retained_original_pair_of_sides
    a S0 (fun x : B=>lo x.val) (fun x : B=>hi x.val) Lc Rc (fun x=>Lr x x.property) r rC vel
  let w := actualS1VisibleWeakHeight (fun x : B=>lo x.val) (fun x : B=>hi x.val)
    (K∩r ⁻¹' S0.past)
  refine ⟨w,WC,fun x=>⟨(W x).1,(W x).2.1,fun t T=>?_⟩⟩
  exact ⟨r (t,x),read _ T,(W x).2.2.1 t T,(W x).2.2.2.1 t T,(W x).2.2.2.2 t T⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_selected_positive_room_builds_weak_height_for_the_retained_original_sides

