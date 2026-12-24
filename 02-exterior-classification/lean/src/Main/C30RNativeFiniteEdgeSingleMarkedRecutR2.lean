import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_REAL_TERMINAL_RHO_OF_THE_SMOOTHED_SECTION_DIRECTLY_PAYS_ITS_ORDINARY_MAXIMAL_RAY_EXCLUSIONS_AND_THE_DOUBLE_ANGULAR_HOMEOMORPHISM_WITH_BOTH_FOOT_READERS
import TOD4_TOD5_S1_ACTUAL_ONE_NATIVE_GAMMA_BAND_AND_ITS_REAL_SMOOTHED_HEIGHT_PRODUCE_THE_DISTINGUISHED_CLOSED_ACAUSAL_CUT_R21
import TOD6_OTHER_END_ACTUAL_NATIVE_ORDINARY_INTRINSIC_PRESSURE_AT_LABEL_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]

/-- This is the actual finite edge in the strengthened native terminal, not any
collection provided with a chart-by-chart phase selection.  The one signed marking
is fixed before receiving ANY of the terminal faces or any particular angular room.
The same physical selected-side identity supplied by the terminal implies the complete
ordinary closure exclusion and a true two-sided foot chart on the correct exterior
at every physical double label, including labels with coincident projections. -/
theorem the_whole_actual_finite_edge_owns_a_single_intrinsic_signed_mark_and_reads_ordinary_nonreturn_and_both_double_feet_from_the_true_terminal_selected_side_at_each_given_label
    (H:ClassificationInput (M:=M) (S:=S))(core:Set H.outside)
    (ac:∀ x y:H.outside,x∈core→y∈core→CausalIn H.g H.timeDirection H.outside x y→x=y):
    let C:=closure (actualS1OriginalInteriorLabels H core) ∩ {l|l.point∉H.outside}
    ∃k:C→Bool×(M×SpaceTimeModel),H.IntrinsicMixedFiniteSectionMark C k ∧
      ∀(l:C)(t:ℝ)(y:SpaceModel)(A:ActualS1NativeTerminalFinitePhysicalFace H l.val.point t y)
        (V U:Set M),l.val.germ=𝓝[V] l.val.point→IsOpen U→l.val.point∈U→
        (∀u:H.outside,u.val∈U∩V→(u∈core↔A.rho u.val=0))→
        let p:=l.val.point
        let K:Set M:={w|∃v:SpaceModel,(A.height v,v)∈A.F.source ∧ A.F (A.height v,v)=(extChartAt STModel A.m) w}
        (p∉H.HplusClosed∩H.HminusClosed→∀s∈H.originalCenteredAffineDomain (k l).2,0<s→
          (H.originalCenteredAffinePhase (k l).2 s).1∉closure (Subtype.val '' core)) ∧
        (p∈H.HplusClosed∩H.HminusClosed→∃R:H.ActualDoubleAxisMark l.val,(k l).2=R.phase true ∧
          (∀ᶠ w in 𝓝 p,w∈R.side→(w∈(Subtype.val:H.outside→M) '' core ↔ w∈K)) ∧
          let E:=K∩closure R.side∩(H.HplusClosed∪H.HminusClosed)
          let Z:=OriginalCornerTransversePlane R.room.axis
          ∃(G:R.room.ActualPhysicalFootChart true R.side)(P:R.room.ActualPhysicalFootChart false R.side)
            (B:Set Z)(N:Set E),IsOpen B ∧ (0:Z)∈B ∧ IsOpen N ∧ (∃w:N,w.val.val=p) ∧
            ∃i:B≃ₜN,(∀v:B,(i v).val.val∈H.HplusClosed→(G.read (i v).val.val).1=v.val) ∧
              (∀v:B,(i v).val.val∈H.HminusClosed→(P.read (i v).val.val).1=v.val) ∧
              (∀w:N,w.val.val∈H.HplusClosed→(i.symm w).val=(G.read w.val.val).1) ∧
              (∀w:N,w.val.val∈H.HminusClosed→(i.symm w).val=(P.read w.val.val).1)):=by
  classical
  intro C
  let P:=chronoPast H.g H.timeDirection H.saturatedEnd
  let F:=chronoFuture H.g H.timeDirection H.saturatedEnd
  have edge:∀l∈C,l.point∈H.HplusClosed∪H.HminusClosed:=by
    intro l hl
    have real:l.point∈closure H.outside:=by
      obtain ⟨V,⟨D,h⟩,v,_⟩:=l.actual
      rcases h with rfl|rfl
      · exact closure_mono D.pos_in v
      · exact closure_mono D.neg_in v
    have cp:l.point∈closure P:=closure_mono (show H.outside⊆P from fun _ h=>h.1) real
    have cf:l.point∈closure F:=closure_mono (show H.outside⊆F from fun _ h=>h.2) real
    have out:l.point∉H.outside:=hl.2
    by_cases hp:l.point∈P
    · exact Or.inr ⟨cf,fun h=>out ⟨hp,interior_subset h⟩⟩
    · exact Or.inl ⟨cp,fun h=>hp (interior_subset h)⟩
  obtain ⟨k,mk⟩:=H.every_complete_genuine_separated_finite_section_has_intrinsic_mixed_marks C edge
  refine ⟨k,mk,?_⟩
  intro l t y A V U germ uOpen uAt receives p K
  have select (side:Set M)(ins:side⊆H.outside)(eg:l.val.germ=𝓝[side] p):
      ∀ᶠ w in 𝓝 p,w∈side→(w∈(Subtype.val:H.outside→M) '' core ↔ w∈K):=by
    have sideV:∀ᶠ w in 𝓝[side] p,w∈V:=by rw [←eg,germ];exact self_mem_nhdsWithin
    filter_upwards [eventually_nhdsWithin_iff.mp sideV,uOpen.mem_nhds uAt,A.zero_germ] with w hV hU eq
    intro ws
    let i:H.outside:=⟨w,ins ws⟩
    have val:w∈(Subtype.val:H.outside→M) '' core↔i∈core:=by
      constructor
      · rintro ⟨v,hv,e⟩
        exact (show v=i from Subtype.ext e) ▸ hv
      · exact fun hi=>⟨i,hi,rfl⟩
    exact val.trans ((receives i ⟨hU,hV ws⟩).trans eq)
  constructor
  · intro ordinary
    have alt:(p∈H.HplusClosed ∧ p∉H.HminusClosed) ∨ (p∈H.HminusClosed ∧ p∉H.HplusClosed):=by
      rcases edge l.val l.property with h|h
      · exact Or.inl ⟨h,fun j=>ordinary ⟨h,j⟩⟩
      · exact Or.inr ⟨h,fun j=>ordinary ⟨j,h⟩⟩
    have whole:=select H.outside Subset.rfl (H.other_end_actual_ordinary_label_is_single_exterior_germ l.val alt)
    have inside:∀ᶠ w in 𝓝 p,w∈K→w∈H.outside→w∈Subtype.val '' core:=by
      filter_upwards [whole] with w hw
      exact fun hk wOut=>(hw wOut).mpr hk
    exact H.the_true_original_terminal_defining_function_at_a_genuine_ordinary_finite_section_label_excludes_every_positive_attained_flight_of_its_intrinsically_marked_signed_maximal_ray core C l K A.rho A.rho_smooth A.rho_zero A.zero_germ A.tangent_positive inside ac mk ordinary
  · intro double
    obtain ⟨R,phase⟩:=(mk l).2.2.1 double
    refine ⟨R,phase,select R.side R.inside R.germ,?_⟩
    exact R.room.the_true_original_terminal_defining_function_at_a_genuine_double_label_produces_the_whole_local_angular_homeomorphism_on_both_physical_faces_and_its_two_actual_foot_readers R.orientation R.side R.sideRead K A.rho A.rho_smooth A.rho_zero A.zero_germ A.tangent_positive
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_whole_actual_finite_edge_owns_a_single_intrinsic_signed_mark_and_reads_ordinary_nonreturn_and_both_double_feet_from_the_true_terminal_selected_side_at_each_given_label
