import TOD4_TOD5_S1_ACTUAL_ONE_RAW_CENTERED_TRUE_WEAK_HEIGHT_DELIVERS_A_STRUCTURED_CANONICAL_CONTACT_ROOM_WITH_ITS_EXACT_OLD_ANCHOR_R8
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 5300000 in
/-- A truly future-timelike nonlinear written line gives an
actual model TimelikePiece even when its velocity varies.
Its curve is exactly the original physical vertical with
an increasing affine change of time, not the affine line
through the tangent at one height. -/
theorem actualS1_a_genuine_nonlinear_vertical_with_its_true_velocity_is_an_original_physical_timelike_piece
    (H : ClassificationInput (M:=M) (S:=S)) (m : M)
    (f v : ℝ→SpaceTimeModel) (a b : ℝ) (A : a<b)
    (D : ∀ t∈Icc a b,HasDerivAt f (v t) t)
    (win : ∀ t∈Icc a b,f t∈(extChartAt STModel m).target)
    (T : ∀ t∈Icc a b,ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) (f t) (v t)) :
    TimelikePiece H.g H.timeDirection
      ((extChartAt STModel m).symm (f a)) ((extChartAt STModel m).symm (f b)) := by
  let k := b-a
  have k₀ : 0<k := sub_pos.mpr A
  let s (t : ℝ) := a+k*t
  have s0 : s 0=a := by simp [s]
  have s1 : s 1=b := by dsimp [s,k]; ring
  have sJ (t : ℝ) (T : t∈Icc (0:ℝ) 1) : s t∈Icc a b := by
    have E := mul_nonneg k₀.le T.1
    have F := mul_le_mul_of_nonneg_left T.2 k₀.le
    dsimp [k] at F
    exact ⟨by dsimp [s]; linarith only [E],by dsimp [s,k]; linarith only [F]⟩
  let c := f∘s
  let w := fun t=>k•v (s t)
  have cD (t : ℝ) (T : t∈Icc (0:ℝ) 1) : HasDerivAt c (w t) t := by
    have p : HasDerivAt s k t := by
      simpa only [s,id_eq,mul_one] using (((hasDerivAt_id t).const_mul k).const_add a)
    exact (D (s t) (sJ t T)).scomp t p
  have cC : ContinuousOn c (Icc (0:ℝ) 1) := fun t T=>(cD t T).continuousAt.continuousWithinAt
  have cW : MapsTo c (Icc (0:ℝ) 1) (extChartAt STModel m).target := fun t T=>win _ (sJ t T)
  have timelike (t : ℝ) (T' : t∈Ioo (0:ℝ) 1) :
      ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) (c t) (w t) := by
    have R := T (s t) (sJ t (Ioo_subset_Icc_self T'))
    change chartB (coordTensor H.g m) (c t) (k•v (s t)) (k•v (s t))<0∧
      chartB (coordTensor H.g m) (c t) (k•v (s t)) (writtenTime H.timeDirection m (c t))<0
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact ⟨mul_neg_of_pos_of_neg k₀ (mul_neg_of_pos_of_neg k₀ R.1),mul_neg_of_pos_of_neg k₀ R.2⟩
  have real := actualTimelikePiece_of_inverseChart H.g H.timeDirection m c w cC cW
    (fun t T=>cD t (Ioo_subset_Icc_self T))
    (fun t T=>(chartTimelike_iff H.g H.timeDirection m (c t) (cW (Ioo_subset_Icc_self T)) (w t)).mp (timelike t T))
  simpa only [c,Function.comp_apply,s0,s1] using real

set_option maxHeartbeats 4800000 in
/-- Read the nonlinear true product's vertical piece in the
actual copied short weak room. Both projected endpoints are
exactly the original marked events. A small real time interval
is sufficient; its opposite artificial cap does not enter. -/
theorem _root_.EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_same_written_weak_room_has_true_future_vertical_pieces_on_every_internal_interval
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (x : SpaceModel) (X : x∈N.Z) (a b : ℝ) (A : a<b) (AB : Icc a b⊆W.J) :
    TimelikePiece H.g H.timeDirection
      (π (W.f a (e.symm x))) (π (W.f b (e.symm x))) := by
  classical
  let f := fun t=>N.F (t,x)
  let C := extChartAt STModel N.m
  have R (t : ℝ) (T : t∈Icc a b) := N.native (t,x) ⟨AB T,X⟩
  have J (t : ℝ) (T : t∈Icc a b) := (R t T).2.2.2.2
  have ext (t : ℝ) (T : t∈Icc a b) : C.symm (f t)=π (W.f t (e.symm x)) := by
    change C.symm (N.F (t,x))=_
    rw [(R t T).2.2.1,C.left_inv (R t T).2.2.2.1]
  let v := fun t : ℝ=> if T : t∈Icc a b then Classical.choose (J t T) else 0
  have B (t : ℝ) (T' : t∈Icc a b) : HasDerivAt f (v t) t∧
      ChartTimelike (coordTensor H.g N.m) (writtenTime H.timeDirection N.m) (f t) (v t) := by
    simpa only [v,dite_eq_left T',f] using (Classical.choose_spec (J t T'))
  have P := actualS1_a_genuine_nonlinear_vertical_with_its_true_velocity_is_an_original_physical_timelike_piece
    H N.m f v a b A (fun t T=>(B t T).1)
    (fun t T=>by change N.F (t,x)∈C.target; rw [(R t T).2.2.1]; exact C.map_source (R t T).2.2.2.1)
    (fun t T=>(B t T).2)
  rwa [ext a ⟨le_rfl,A.le⟩,ext b ⟨A.le,le_rfl⟩] at P

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_a_genuine_nonlinear_vertical_with_its_true_velocity_is_an_original_physical_timelike_piece
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_same_written_weak_room_has_true_future_vertical_pieces_on_every_internal_interval
