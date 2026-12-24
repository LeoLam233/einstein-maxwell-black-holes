import TOD4_TOD5_S1_ACTUAL_REAL_OLD_AND_NEW_PHYSICAL_CLOCKS_GLUE_ONE_ACAUSAL_RELATIVELY_CLOSED_INTERFACE_IN_THE_ORIGINAL_DOC
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_NATIVE_STRICT_CONORMAL_IS_THE_ORIGINAL_MANIFOLD_CROSSING_CLOCK_ON_THE_SAME_ROOM_R2
import TOD4_TOD5_S1_ACTUAL_VISIBLE_WEAK_GRAPH_REUSES_ONE_RETAINED_ORIGINAL_PAIR_OF_SIDES_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2700000 in
/-- The retained original old-cut side bookkeeping itself pays
the genuine strictly oriented local physical clock outside the
new smoothing band. No separate acausality or regularity
hypothesis is needed on that unchanged part of the cut. -/
theorem ClassificationInput.actualS1_its_retained_original_old_cut_sides_already_have_their_actual_local_strict_physical_clocks
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (D : ActualS1RetainedOriginalSides H a) :
    ∀ z∈(D.past∪D.future)ᶜ,ActualS1LocalPhysicalSideClock H D.past D.future z := by
  intro z Z
  have B : z∈D.past∪D.future∪H.cutComponent a := by rw [D.cover]; exact mem_univ _
  have zS : z∈H.cutComponent a := B.elim (fun C=>(Z C).elim) id
  obtain ⟨I,zI,locals⟩ := D.clocks ⟨z,zS⟩
  obtain ⟨A,AR,Ao,zA⟩ := mem_nhds_iff.mp locals
  let X : Set M := Subtype.val '' A
  have Xo : IsOpen X := H.actualOutside_isOpen.isOpenMap_subtype_val _ Ao
  have zX : z.val∈X := ⟨z,zA,rfl⟩
  let e := extChartAt STModel I.a
  let d := (Prod.fst : ℝ×SpaceModel→ℝ)∘I.e.symm
  have Ze : e z.val∈e.target := e.map_source (I.dom zI)
  have P : z.val∈range H.cut.inclusion := connectedComponentIn_subset H.cutInExterior a zS
  obtain ⟨DS,Pos,_,_⟩ := I.jet z.val zI P
  obtain ⟨L,Ln,LS⟩ := DS.contDiffOn (m:=1) (by simp) (by simp)
  let V := interior L∩e.target
  have Vo : IsOpen V := isOpen_interior.inter (isOpen_extChartAt_target I.a)
  have zV : e z.val∈V := ⟨mem_interior_iff_mem_nhds.mpr Ln,Ze⟩
  have VR : ContDiffOn ℝ 1 d V := LS.mono (inter_subset_left.trans interior_subset)
  let cone := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
    H.timelike_direction I.a (inter_subset_right : V⊆e.target)
  have DC : ContinuousOn (fderiv ℝ d) V := (VR.fderiv_of_isOpen Vo (m:=0) (by norm_num)).continuousOn
  have N := actualS1_original_conormal_stays_positive_on_nearby_true_future_directions
    (coordTensor H.g I.a) (writtenTime H.timeDirection I.a) V Vo _ zV cone
    ((actualChartB_smooth H.g H.g_smooth I.a).continuousOn.mono inter_subset_right) (fderiv ℝ d) DC Pos
  obtain ⟨T,TR,To,zT⟩ := mem_nhds_iff.mp N
  have TV : T⊆V := fun _ Y=>(TR Y).1
  let U := e.source∩e ⁻¹' T
  obtain ⟨Uo,S,F⟩ := H.actualS1_strict_native_conormal_is_the_original_manifold_local_clock_differential
    I.a T To (TV.trans inter_subset_right) d (VR.mono TV) (fun _ Y=>(TR Y).2)
  have UZ : z.val∈U := ⟨I.dom zI,zT⟩
  have d₀ : (d∘e) z.val=0 := (I.eq0 z.val zI).mp P
  refine ⟨U∩X,d∘e,Uo.inter Xo,⟨UZ,zX⟩,d₀,S.mono inter_subset_left,?_,?_⟩
  · intro y Y
    obtain ⟨q,Q,E⟩ := Y.2
    have Eq : q=y := Subtype.ext E
    have L : y∈A := Eq ▸ Q
    exact ⟨(AR L).2.2.1.symm,(AR L).2.2.2.symm⟩
  · exact fun y Y=>F y Y.1

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_its_retained_original_old_cut_sides_already_have_their_actual_local_strict_physical_clocks

