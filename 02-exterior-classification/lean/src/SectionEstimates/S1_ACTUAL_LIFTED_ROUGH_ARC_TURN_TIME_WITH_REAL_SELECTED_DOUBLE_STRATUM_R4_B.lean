import TOD4_TOD5_S1_ACTUAL_LIFTED_ROUGH_ARC_STAYS_IN_OWN_SELECTED_CLOSED_BRANCH_R3
import TOD4_TOD5_S1_ACTUAL_SELECTED_DOUBLE_FACE_HAS_TRUE_STRICT_CONORMAL_GERM_R7_B
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_CHRONOLOGY_LABELS_INHERIT_AND_TURN_R6

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

/-- A single continuously lifted original rough arc cannot dwell on
the double horizon even if two exterior labels project to its
turning event. The chosen one is kept throughout the neighborhood. -/
theorem ClassificationInput.actualS1_one_lifted_original_rough_arc_cannot_dwell_on_double_horizon
    (H : ClassificationInput (M:=M) (S:=S)) {Γ : Set M} {b : ℝ→M} {l t : ℝ}
    (a : ActualS1SameOriginalRoughCausalArc H Γ b l) (T : t∈Ioo (0:ℝ) l)
    (lifted : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (C : ContinuousAt lifted t) (P : ∀ s,(lifted s).point=b s) :
    ¬(∀ᶠ s in 𝓝 t,b s∈H.HplusClosed∩H.HminusClosed) := by
  intro D
  have d := D.self_of_nhds
  obtain ⟨J,F,side,_O,_C,_S,_A,same,L⟩ :=
    H.actualS1_lifted_original_arc_keeps_one_actual_selected_closed_branch_at_turn
      b lifted t C P d.1 d.2
  have con := J.actualS1_same_selected_double_face_has_true_strict_conormal_germ side F same
  exact H.actualS1_native_rough_arc_cannot_stay_in_a_strict_original_graph_germ a T con (L.and D)

/-- The old author's open labels are literally the past/future
chronologies of the same saturated original end, not proxies.
Use only two interior events; existence of such witnesses close
to prescribed open endpoint bands follows by continuity. -/
theorem ClassificationInput.actualS1_same_lifted_rough_arc_has_one_physical_turn_in_original_chronology
    (H : ClassificationInput (M:=M) (S:=S)) {Γ : Set M} {b : ℝ→M} {l : ℝ}
    (A : ActualS1SameOriginalRoughCausalArc H Γ b l)
    (lifted : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (liftC : ∀ s∈Ioo (0:ℝ) l,ContinuousAt lifted s)
    (read : ∀ s,(lifted s).point=b s)
    (s d : ℝ) (S' : s∈Ioo (0:ℝ) l) (D : d∈Ioo (0:ℝ) l) (sd : s<d) :
    let I := saturation H.flow (endTail H.selectedEnd.ι H.R)
    let P := chronoPast H.g H.timeDirection I
    let F := chronoFuture H.g H.timeDirection I
    (∀ x∈Γ,x∈P→x∈F→ActualS1StrictConormalGerm H Γ x) →
    b s∈P→b d∈F→
    ∃ t∈Ioo s d,b t∉P ∧ b t∉F ∧ MapsTo b (Ico s t) P ∧ MapsTo b (Ioc t d) F := by
  intro I P F inside start finish
  have Po : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have O := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (O.mem_nhds X) (fun q Q=>⟨z,Z,Q⟩)
  have Fo : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have O := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (O.mem_nhds X) (fun q Q=>⟨z,Z,Q⟩)
  have all (t : ℝ) (T : t∈Ioo (0:ℝ) l) : b t∈Γ := A.2.2.1 (Ioo_subset_Icc_self T)
  have main : Ioo (0:ℝ) l ⊆ (b ⁻¹' (P∩F))ᶜ := by
    intro u U x
    exact H.actualS1_native_rough_arc_cannot_stay_in_a_strict_original_graph_germ A U
      (inside _ (all u U) x.1 x.2)
      ((show ∀ᶠ t in 𝓝 u,t∈Ioo (0:ℝ) l from isOpen_Ioo.mem_nhds U).mono all)
  let P' := (fun a=>b (s+a))⁻¹' P
  let F' := (fun a=>b (s+a))⁻¹' F
  have Xc : Continuous (fun a=>b (s+a)) := A.2.1.comp (continuous_const.add continuous_id)
  have fill (x : ℝ) (X : x∈Icc (0:ℝ) (d-s)) : s+x∈Ioo (0:ℝ) l :=
    ⟨by linarith only [S'.1,X.1],by linarith only [D.2,X.2]⟩
  have backward (x : ℝ) (X : x∈Icc (0:ℝ) (d-s)) (y : ℝ) (Y : y∈Icc (0:ℝ) (d-s)) (xy : x≤y)
      (Q : y∈P') : x∈P' := by
    obtain ⟨z,Z,h⟩ := Q
    exact ⟨z,Z,(H.actualS1_same_rough_original_arc_interior_times_absorb_ambient_chronology
      A _ _ (fill _ X) (fill _ Y) (add_le_add_right xy s)).2 _ h⟩
  have forward (x : ℝ) (X : x∈Icc (0:ℝ) (d-s)) (y : ℝ) (Y : y∈Icc (0:ℝ) (d-s)) (xy : x≤y)
      (Q : x∈F') : y∈F' := by
    obtain ⟨z,Z,h⟩ := Q
    exact ⟨z,Z,(H.actualS1_same_rough_original_arc_interior_times_absorb_ambient_chronology
      A _ _ (fill _ X) (fill _ Y) (add_le_add_right xy s)).1 _ h⟩
  have room (a b' : ℝ) (a0 : 0≤a) (ab : a<b') (bb : b'≤d-s) :
      ∃ u∈Ioo a b',u∈P'∨u∈F' := by
    by_contra no
    let u := (a+b')/2
    have uI : u∈Ioo a b' := ⟨by dsimp only [u];linarith only [ab],by dsimp only [u];linarith only [ab]⟩
    have atCorner (q : ℝ) (Q : q∈Ioo (s+a) (s+b')) : b q∈Γ\(P∪F) := by
      have Iq : q-s∈Ioo a b' := ⟨by linarith only [Q.1],by linarith only [Q.2]⟩
      have K := fill _ ⟨a0.trans Iq.1.le,Iq.2.le.trans bb⟩
      rw [show s+(q-s)=q by ring] at K
      refine ⟨all q K,fun L=>no ⟨q-s,Iq,?_⟩⟩
      change b (s+(q-s))∈P ∨ b (s+(q-s))∈F
      rwa [show s+(q-s)=q by ring]
    have V : s+u∈Ioo (s+a) (s+b') := ⟨add_lt_add_right uI.1 s,add_lt_add_right uI.2 s⟩
    have mid : s+u∈Ioo (0:ℝ) l := fill _ ⟨a0.trans uI.1.le,uI.2.le.trans bb⟩
    have Q : ∀ᶠ q in 𝓝 (s+u), b q∈H.HplusClosed∩H.HminusClosed := by
      filter_upwards [isOpen_Ioo.mem_nhds V] with q R
      have no := (atCorner q R).2
      have E : b q∈closure H.outside := by
        rw [←read q]
        exact original_actual_side_germ_base_point_in_exterior_closure H.outside (lifted q)
      exact (H.actualS1_original_chronology_exact_strata_on_exterior_closure E).2.2.2.mpr
        ⟨fun w=>no (Or.inl w),fun w=>no (Or.inr w)⟩
    exact H.actualS1_one_lifted_original_rough_arc_cannot_dwell_on_double_horizon
      A mid lifted (liftC _ mid) read Q
  obtain ⟨u,U,up,uf,left,right⟩ := Tod4.actualS1_original_graph_causal_tags_force_one_common_turn_time
    P' F' (Po.preimage Xc) (Fo.preimage Xc) (d-s) (sub_pos.mpr sd)
    (show b (s+0)∈P by rw [add_zero]; exact start)
    (show b (s+(d-s))∈F by rw [show s+(d-s)=d by ring]; exact finish)
    backward forward (fun x X xp xf=>main (fill _ X) ⟨xp,xf⟩) room
  refine ⟨s+u,⟨by linarith only [U.1],by linarith only [U.2]⟩,up,uf,?_,?_⟩
  · intro v V
    have J := left (show v-s∈Ico (0:ℝ) u from ⟨sub_nonneg.mpr V.1,by linarith only [V.2]⟩)
    change b (s+(v-s))∈P at J
    rwa [show s+(v-s)=v by ring] at J
  · intro v V
    have J := right (show v-s∈Ioc u (d-s) from ⟨by linarith only [V.1],sub_le_sub_right V.2 s⟩)
    change b (s+(v-s))∈F at J
    rwa [show s+(v-s)=v by ring] at J

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_one_lifted_original_rough_arc_cannot_dwell_on_double_horizon
#print axioms EMClassification.ClassificationInput.actualS1_same_lifted_rough_arc_has_one_physical_turn_in_original_chronology
