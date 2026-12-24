import TOD4_TOD5_S1_ACTUAL_THE_SAME_FINITE_ZERO_SHEET_HAS_ONE_CONNECTED_PHYSICAL_ROOM_ABOVE_ITS_ORIGINAL_SIGNED_ROOTS_R3
import TOD4_TOD5_S1_ACTUAL_THE_TWO_TRUE_OUTGOING_NULL_AXES_GIVE_A_COMMON_INWARD_TANGENT_OF_THE_SAME_SMOOTH_FINITE_CUT_R4
import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_LABEL_SIGNED_KEEPS_FUTURE_COLUMN_R2

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 7500000 in
/-- At the supplied selected double label, the genuine finite section,
written by any of its actual physical defining germs, has one connected
open half-room on that label's side. The trace of the *same* zero sheet
is the maximum of the same two original constraints' true roots.
An ambient point with a different separated label is never identified. -/
theorem ClassificationInput.actualS1_the_selected_original_double_label_owns_a_full_connected_half_room_of_the_same_smooth_finite_cut
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hP : l.point∈H.HplusClosed) (hM : l.point∈H.HminusClosed)
    (K : Set M) (ρ : M→ℝ)
    (Sρ : ContMDiffAt STModel RModel ∞ ρ l.point) (zρ : ρ l.point=0)
    (real : ∀ᶠ q in 𝓝 l.point,ρ q=0↔q∈K)
    (sound : ∀ v : TVec l.point,v≠0→mfderiv STModel RModel ρ l.point v=0→0<H.g l.point v v)
    (V : Set M) (readV : l.germ=𝓝[V] l.point) (Good : Set M) (good : Good∈𝓝 l.point) :
    ∃ side : Set M,IsOpen side∧side⊆H.outside∧l.germ=𝓝[side] l.point∧
      ∃ P : ActualS1FiniteHalfRoom l.point K side,P.U⊆Good∧(∀ u∈P.U,u∈V↔u∈side) := by
  obtain ⟨D,T,side,f,g,SO,_,SD,sg,zf,zg,cf,cg,df,dg,sign⟩ :=
    H.actual_selected_corner_label_signed_germ_keeps_its_future_column l hP hM
  let p := l.point
  let e := extChartAt STModel p
  let z := e p
  obtain ⟨θ,v,hθ,cθ,sheet,vert,tan,dlo,dhi⟩ :=
    D.actualS1_the_same_smooth_finite_cut_has_one_tangent_inward_for_both_of_its_true_selected_null_faces
      T K ρ Sρ zρ real sound
  have fpos : 0<fderiv ℝ f z v := by
    rw [df]
    change 0 < (D.frame.symm v).1 - fderiv ℝ D.lowerSpatialContinuation 0 (D.frame.symm v).2
    exact sub_pos.mpr dlo
  have gpos : 0<fderiv ℝ g z v := by
    rw [dg,neg_apply]
    change 0 < -((D.frame.symm v).1 - fderiv ℝ D.upperSpatialContinuation 0 (D.frame.symm v).2)
    exact neg_pos.mpr (sub_neg.mpr dhi)
  have E : ∀ᶠ u in 𝓝 p,(u∈V)=(u∈side) :=
    nhdsWithin_eq_iff_eventuallyEqSet.mp (readV.symm.trans sg)
  let U : Set M := Good∩{u | u∈V↔u∈side}
  have known : ∀ᶠ u in 𝓝 p,u∈Good := good
  have UN : U∈𝓝 p := known.and (E.mono (fun u X=>Iff.of_eq X))
  obtain ⟨P,Psub⟩ := actualS1_actual_tangent_for_both_true_signs_owns_the_whole_connected_half_room
    p K side θ f g D.frame v U UN hθ zf zg cθ cf cg sheet sign vert tan fpos gpos
  exact ⟨side,SO,SD,sg,P,Psub.trans inter_subset_left,fun u Uu=>(Psub Uu).2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_selected_original_double_label_owns_a_full_connected_half_room_of_the_same_smooth_finite_cut
