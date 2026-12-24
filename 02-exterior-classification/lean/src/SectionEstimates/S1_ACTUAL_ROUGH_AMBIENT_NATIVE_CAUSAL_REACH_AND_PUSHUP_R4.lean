import TOD4_S1_ACTUAL_BOUNDED_WIDER_LIMIT_GIVES_SAME_FINITE_ORIGINAL_CAUSAL_ARC
import TOD4_S1_ACTUAL_ROUGH_NATIVE_NORMAL_ROOM_ACTUAL_CAUSAL_RELATION
import TOD6_HORIZON_ACTUAL_NORMAL_TRACE_COMPACT_BUFFER_R2
import CAUSAL_ACTUAL_INTERVAL_LOCAL_TO_GLOBAL
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A genuine Lipschitz limiting arc gives ambient causal reach
between nearby interior parameters, including when the arc lies
in the boundary of the distinguished exterior. The normal room
is built at the event in the very same native chart used by the
a.e. jets. This needs no smooth horizon or generic push-up axiom. -/
theorem ClassificationInput.actualS1_same_rough_arc_has_actual_local_ambient_causal_reach
    (H : ClassificationInput (M:=M) (S:=S)) {Γ : Set M} {b : ℝ→M} {l t : ℝ}
    (A : ActualS1SameOriginalRoughCausalArc H Γ b l) (T : t∈Ioo (0:ℝ) l) :
    ∃ r>0,∀ a∈ball t r,∀ d∈ball t r,a≤d→
      CausalIn H.g H.timeDirection (univ : Set M) ⟨b a,mem_univ _⟩ ⟨b d,mem_univ _⟩ := by
  obtain ⟨p,r,m,K,ell,r0,_m0,_inn,src,lip,jet,_pace⟩ := A.2.2.2 t T
  let e := extChartAt STModel p
  let x := e ∘ b
  let z := x t
  have bS : b t∈e.source := src (mem_ball_self r0)
  have zO : z∈e.target := e.map_source bS
  obtain ⟨G⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target
    (isOpen_extChartAt_target p) (Subset.refl _) z zO
  obtain ⟨B⟩ := G.normalBox_exists
  have W : ChartCone (coordTensor H.g p) e.target (writtenTime H.timeDirection p) :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p (Subset.refl _)
  have xC : ContinuousAt x t :=
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds bS)).comp A.2.1.continuousAt
  have E : ∀ᶠ s in 𝓝 t,x s∈ball z B.r ∧ s∈ball t r :=
    (xC.tendsto.eventually (ball_mem_nhds z B.r_pos)).and (ball_mem_nhds t r0)
  obtain ⟨δ,δ0,Q⟩ := Metric.eventually_nhds_iff.mp E
  refine ⟨δ,δ0,fun a aN d dN ad=>?_⟩
  have sub (s : ℝ) (S : s∈Icc a d) : dist s t<δ := by
    have aN' : |a-t|<δ := by simpa only [mem_ball,Real.dist_eq] using aN
    have dN' : |d-t|<δ := by simpa only [mem_ball,Real.dist_eq] using dN
    rw [Real.dist_eq,abs_lt]
    exact ⟨(abs_lt.mp aN').1.trans_le (sub_le_sub_right S.1 t),
      (sub_le_sub_right S.2 t).trans_lt (abs_lt.mp dN').2⟩
  have TL : LipschitzOnWith K x (Icc a d) := lip.mono (fun s S=>(Q (sub s S)).2)
  have TJ : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      ∃ v,HasDerivAt x v s ∧ ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) (x s) v := by
    filter_upwards [jet] with s J S
    obtain ⟨D,C⟩ := J (Q (sub s (Ioo_subset_Icc_self S))).2
    exact ⟨deriv x s,D.hasDerivAt,C⟩
  have trace := chart_lipschitz_causal_trace_from_actual_local_segment
    (coordTensor H.g p) (writtenTime H.timeDirection p) z B.r a d B.r_pos x K TL
    (fun s S=>(Q (sub s S)).1) TJ
  have real := actualS1_rough_native_normal_room_gives_actual_causal_relation
    H.g H.timeDirection p (D:=(univ : Set M)) (Subset.refl _) (fun _ _=>mem_univ _) B W x a d ad trace
  have xa : (⟨e.symm (x a),mem_univ _⟩ : (univ : Set M)) = ⟨b a,mem_univ _⟩ :=
    Subtype.ext (e.left_inv (src (Q aN).2))
  have xd : (⟨e.symm (x d),mem_univ _⟩ : (univ : Set M)) = ⟨b d,mem_univ _⟩ :=
    Subtype.ext (e.left_inv (src (Q dN).2))
  change CausalIn H.g H.timeDirection (univ : Set M)
    ⟨e.symm (x a),mem_univ _⟩ ⟨e.symm (x d),mem_univ _⟩ at real
  rw [xa,xd] at real
  exact real

/-- The true ambient chronology absorbs an actual causal reach on
either side, including at the boundary where relative-DOC push-up
does not apply. Every link is an original physical causal piece. -/
theorem ClassificationInput.actualS1_original_ambient_causal_reach_preserves_chronology
    (H : ClassificationInput (M:=M) (S:=S)) {D : Set M} {a d : D}
    (R : CausalIn H.g H.timeDirection D a d) :
    AbsorbsStrict (Chronological H.g H.timeDirection) a.val d.val := by
  have piece {a d : D} (P : CausalPieceIn H.g H.timeDirection D a d) :
      AbsorbsStrict (Chronological H.g H.timeDirection) a.val d.val := by
    obtain ⟨c,c0,c1,_cD,cC,cJ⟩ := P
    let C := Chronological H.g H.timeDirection
    choose N No Ni push using actual_local_pushup H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction
    have U (f : M) : IsOpen {q | C f q} := chronologyActualPoint_futureOpen H.g H.g_smooth
      H.lorentz H.timeDirection H.direction_continuous H.timelike_direction f
    have W (f : M) : IsOpen {q | C q f} := chronologyActualPoint_pastOpen H.g H.g_smooth
      H.lorentz H.timeDirection H.direction_continuous H.timelike_direction f
    rw [←c0,←c1]
    apply actual_interval_local_to_global (AbsorbsStrict C) (AbsorbsStrict.refl C)
      (fun _ _ _ x y=>x.trans y) N No Ni c cC
    intro x s t s0 t1 st h
    have S : Icc s t⊆Icc (0:ℝ) 1 := Icc_subset_Icc s0 t1
    have U' : Ioo s t⊆Ioo (0:ℝ) 1 := Ioo_subset_Ioo s0 t1
    obtain ⟨left,right⟩ := push x c s t st h (cC.mono S) (fun j J=>cJ j (U' J))
    constructor
    · intro y Y
      obtain ⟨w,W',YZ⟩ := left _ (U y) Y
      exact W'.trans YZ
    · intro y Y
      obtain ⟨w,W',ZY⟩ := right _ (W y) Y
      exact ZY.trans W'
  induction R with
  | refl => exact AbsorbsStrict.refl _ _
  | tail _ P IH => exact IH.trans (piece P)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_rough_arc_has_actual_local_ambient_causal_reach
#print axioms EMClassification.ClassificationInput.actualS1_original_ambient_causal_reach_preserves_chronology
