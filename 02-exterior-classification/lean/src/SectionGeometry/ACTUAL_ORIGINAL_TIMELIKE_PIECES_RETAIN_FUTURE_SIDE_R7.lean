import TOD4_S1_ACTUAL_TIMELIKE_PIECE_NATIVE_CUT_SEES_ENDPOINT_SIGN_R6
import TOD4_S1_ACTUAL_CLOSED_ARC_NO_REVERSE_SIDE_AT_CONTINUOUS_JOINS
import TOD4_S1_ACTUAL_CLOSED_ARC_PAST_BACKWARD_AT_CONTINUOUS_JOINS
import DOC_CAUSAL_RESTRICTION_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- At finite joins of true original timelike pieces, the actual
future side cannot be exited. The point weights and cut sides
are for the fixed original DOC, not a wider cone extension. -/
theorem ClassificationInput.actualS1_finite_original_timelike_pieces_preserve_both_cut_sides
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (P F : Set H.outside) (Po : IsOpen P) (Fo : IsOpen F)
    (PF : Disjoint P F) (all : P∪F∪H.cutComponent a=univ)
    (localSigns : ∀ x : H.cutComponent a,
      ∃ I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion),
        x.val.val∈I.U ∧ ∀ᶠ y in 𝓝 x.val,
        y.val∈I.U ∧ (y∈H.cutComponent a↔I.clock y.val=0) ∧
        (y∈P↔I.clock y.val<0) ∧ (y∈F↔0<I.clock y.val))
    (x y : H.outside) (r : Chronological H.g H.timeDirection x.val y.val) :
    (x∈F→y∈F)∧(y∈P→x∈P) := by
  classical
  let A := saturation H.flow (endTail H.selectedEnd.ι H.R)
  have one (p q : H.outside) (h : TimelikePiece H.g H.timeDirection p.val q.val) :
      (p∈F→q∈F)∧(q∈P→p∈P) := by
    obtain ⟨c,c0,c1,cC,cV⟩ := h
    have I' (t : ℝ) (T : t∈Icc (0:ℝ) 1) : c t∈H.outside := by
      by_cases T0 : t=0
      · rw [T0,c0]; exact p.property
      by_cases T1 : t=1
      · rw [T1,c1]; exact q.property
      have L := timelikePiece_positiveAffineCut H.g H.timeDirection c (a:=0) (b:=t)
        le_rfl (lt_of_le_of_ne T.1 (Ne.symm T0)) T.2 cC cV
      have R := timelikePiece_positiveAffineCut H.g H.timeDirection c (a:=t) (b:=1)
        T.1 (lt_of_le_of_ne T.2 T1) le_rfl cC cV
      rw [c0] at L
      rw [c1] at R
      exact chronoPastFuture_mem_of_between H.g H.timeDirection A p.property q.property
        (Relation.TransGen.single L) (Relation.TransGen.single R)
    let e : ℝ→H.outside := fun t=>if J : t∈Icc (0:ℝ) 1 then ⟨c t,I' t J⟩ else p
    have read (t : ℝ) (T : t∈Icc (0:ℝ) 1) : (e t).val=c t := by simp only [e,dite_eq_left T]
    have eC : ContinuousOn e (Icc (0:ℝ) 1) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let S := Icc (0:ℝ) 1
      change Continuous (fun t : S=>e t.val)
      have X : (fun t : S=>e t.val)=(fun t : S=>(⟨c t.val,I' t.val t.property⟩ : H.outside)) := by
        funext t
        exact Subtype.ext (read t.val t.property)
      rw [X]
      exact (continuousOn_iff_continuous_domRestrict.mp cC).subtype_mk _
    have e0 : e 0=p := Subtype.ext ((read 0 ⟨le_rfl,zero_le_one⟩).trans c0)
    have e1 : e 1=q := Subtype.ext ((read 1 ⟨zero_le_one,le_rfl⟩).trans c1)
    have contact (t : ℝ) (T : t∈Icc (0:ℝ) 1) (C : e t∈H.cutComponent a) :
        (∀ᶠ s in 𝓝[<] t,s∈Icc (0:ℝ) 1→e s∈P) ∧
        (∀ᶠ s in 𝓝[>] t,s∈Icc (0:ℝ) 1→e s∈F) := by
      obtain ⟨I,X,R⟩ := localSigns ⟨e t,C⟩
      have XT : c t∈I.U := by rwa [←read t T]
      have XS : c t∈range H.cut.inclusion := by
        rw [←read t T]
        exact connectedComponentIn_subset H.cutInExterior a C
      have L : ∀ᶠ s in 𝓝 t,s∈Icc (0:ℝ) 1→
          ((e s∈P↔I.clock (e s).val<0)∧(e s∈F↔0<I.clock (e s).val)) := by
        rw [←eventually_nhdsWithin_iff]
        exact ((eC t T).tendsto.eventually R).mono (fun _ X=>X.2.2)
      have sign := H.actualS1_actual_original_timelike_piece_local_cut_clock_crosses I c cC cV t T XT XS
      refine ⟨?_,?_⟩
      · filter_upwards [L.filter_mono nhdsWithin_le_nhds,sign.1] with s V X K
        exact ((V K).1).mpr (by rw [read s K]; exact X K)
      · filter_upwards [L.filter_mono nhdsWithin_le_nhds,sign.2] with s V X K
        exact ((V K).2).mpr (by rw [read s K]; exact X K)
    refine ⟨?_,?_⟩
    · intro P'
      have out := actualS1_closed_arc_cannot_leave_original_future_open_side P F (H.cutComponent a)
        Po Fo PF all e 0 1 zero_le_one eC (fun t T _ C=>(contact t T C).1) (e0.symm ▸ P')
      rwa [e1] at out
    · intro P'
      have out := actualS1_closed_arc_cannot_enter_original_past_open_side P F (H.cutComponent a)
        Po Fo PF all e 0 1 zero_le_one eC (fun t T _ C=>(contact t T C).2) (e1.symm ▸ P')
      rwa [e0] at out
  change Relation.TransGen (TimelikePiece H.g H.timeDirection) x.val y.val at r
  have T : ∀ (z : M) (Y : Relation.TransGen (TimelikePiece H.g H.timeDirection) x.val z)
      (Z : z∈H.outside),(x∈F→(⟨z,Z⟩ : H.outside)∈F)∧((⟨z,Z⟩ : H.outside)∈P→x∈P) := by
    intro z Y
    induction Y with
    | single h =>
        intro Z
        exact one x ⟨_,Z⟩ h
    | @tail m q L R IH =>
        intro Q
        have M : m∈H.outside := chronoPastFuture_mem_of_between H.g H.timeDirection A
          x.property Q L (Relation.TransGen.single R)
        have step := one ⟨m,M⟩ ⟨q,Q⟩ R
        exact ⟨fun m=>(step.1) ((IH M).1 m),fun p=>(IH M).2 (step.2 p)⟩
  exact T y.val r y.property

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_finite_original_timelike_pieces_preserve_both_cut_sides