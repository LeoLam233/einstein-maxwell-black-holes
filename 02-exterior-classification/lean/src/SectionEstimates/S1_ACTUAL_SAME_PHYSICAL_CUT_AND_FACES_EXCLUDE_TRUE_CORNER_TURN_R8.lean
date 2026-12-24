import TOD4_TOD5_S1_ACTUAL_ORIGINAL_ROUGH_TURN_ONLY_NEEDS_LOCAL_VISIBLE_GRAPH_CONTINUITY_R2
import TOD4_TOD5_S1_ACTUAL_SAME_ORDINARY_WEDGE_FACES_PAY_BOTH_PHYSICAL_CONORMAL_TESTS_R6
import TOD4_TOD5_S1_ACTUAL_OLD_CUT_TRUE_VISIBLE_HEIGHT_SMOOTH_FUTURE_CONORMAL_R6

open Set Filter Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 2600000 in
/-- The real old-cut and null-face readings, rather than separate
weak-slope assumptions, exclude a rough causal turn on one
selected physical visible graph. The old cut reads exactly where
the height is strictly between the two actual horizons. -/
theorem ClassificationInput.actualS1_same_visible_graph_actual_old_cut_and_face_readings_exclude_original_turn
    (H : ClassificationInput (M:=M) (S:=S)) {Γ : Set M} {b : ℝ→M} {l a : ℝ}
    (arc : ActualS1SameOriginalRoughCausalArc H Γ b l) (aI : a∈Ioo (0:ℝ) l)
    (A : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (N : ∀ u v,chartB (coordTensor H.g (b a)) (extChartAt STModel (b a) (b a)) (A u) (A v)=
      -u.1*v.1+inner ℝ u.2 v.2)
    (F : ChartTimelike (coordTensor H.g (b a)) (writtenTime H.timeDirection (b a))
      (extChartAt STModel (b a) (b a)) (A (1,0)))
    (lo hi f : SpaceModel→ℝ) (lo0 : lo 0=0) (hi0 : hi 0=0) (f0 : f 0=0)
    (fc : ContinuousAt f (0:SpaceModel)) (Lc : ContDiffAt ℝ 1 lo (0:SpaceModel)) (Hc : ContDiffAt ℝ 1 hi (0:SpaceModel))
    (froom : ∀ᶠ x in 𝓝 (0:SpaceModel),lo x<hi x→ContinuousAt f x)
    (v u : SpaceModel) (hv : ‖v‖=1) (hu : ‖u‖=1) (uv : u≠v)
    (LD : HasFDerivAt lo (innerSL ℝ v) (0:SpaceModel))
    (HD : HasFDerivAt hi (innerSL ℝ u) (0:SpaceModel))
    (U : Set (SpaceModel × ℝ)) (Uo : IsOpen U) :
    let q := b a
    let e := extChartAt STModel q
    let z := e q
    let w := fun x=>A.symm (e (b x)-z)
    (∀ y∈U,let p := e.symm (z+A (y.2,y.1))
      (p∈H.outside ↔ lo y.1<y.2∧y.2<hi y.1) ∧
      (p∈H.HplusClosed ↔ y.2=hi y.1) ∧ (p∈H.HminusClosed ↔ y.2=lo y.1)) →
    (∀ y∈U,z+A (y.2,y.1)∈e.target) →
    (∀ y : SpaceModel,∀ s t : ℝ,(y,s)∈U→(y,t)∈U→Icc s t⊆{t' : ℝ | (y,t')∈U}) →
    (∀ y∈U,ChartTimelike (coordTensor H.g q) (writtenTime H.timeDirection q)
      (z+A (y.2,y.1)) (A (1,0))) →
    (∀ᶠ x in 𝓝 (0:SpaceModel),lo x<hi x→(x,lo x)∈U ∧ (x,hi x)∈U) →
    (∀ᶠ x in 𝓝 (0:SpaceModel),lo x<hi x→lo x≤f x ∧ f x≤hi x ∧
      (lo x<f x→f x<hi x→e.symm (z+A (f x,x))∈range H.cut.inclusion)) →
    (∀ᶠ t in 𝓝[>] a,f (w t).2=(w t).1 ∧ hi (w t).2=(w t).1) →
    (∀ᶠ t in 𝓝[<] a,f (w t).2=(w t).1 ∧ lo (w t).2=(w t).1) → False := by
  intro q e z w read chart line V room cut pos neg
  have lr : ∀ᶠ x in 𝓝 (0:SpaceModel),ContDiffAt ℝ 1 lo x ∧ ContDiffAt ℝ 1 hi x :=
    (Lc.eventually (by decide)).and (Hc.eventually (by decide))
  have face (x : SpaceModel) (gap : lo x<hi x) (L : ContDiffAt ℝ 1 lo x) (R : ContDiffAt ℝ 1 hi x)
      (Ls : (x,lo x)∈U) (Hs : (x,hi x)∈U) :=
    H.actualS1_same_native_positive_wedge_faces_pay_both_true_conormal_tests q A z U Uo lo hi x
      (L.differentiableAt (by simp)) (R.differentiableAt (by simp)) gap read chart line V Ls Hs
  refine H.actualS1_same_original_rough_arc_cannot_turn_on_real_locally_visible_two_face_graph arc aI A N F
    lo hi f lo0 hi0 f0 fc Lc.continuousAt Hc.continuousAt froom u v hu hv uv LD HD pos neg ?_ ?_ ?_
  · obtain ⟨D,DR,Do,D0⟩ := _root_.mem_nhds_iff.mp cut
    filter_upwards [lr,Do.mem_nhds D0,room,froom] with x S Xd R F' X
    have fcX : ContinuousAt f x := F' X.1
    obtain ⟨L,Q,_⟩ := DR Xd X.1
    have FX : (x,f x)∈U := line x _ _ (R X.1).1 (R X.1).2 ⟨L,Q⟩
    have loF : lo x<f x := lt_of_le_of_ne L (Ne.symm X.2.1)
    have hiF : f x<hi x := lt_of_le_of_ne Q X.2.2
    have openLo : ∀ᶠ y in 𝓝 x,lo y<f y := S.1.continuousAt.eventually_lt fcX loF
    have openHi : ∀ᶠ y in 𝓝 x,f y<hi y := fcX.eventually_lt S.2.continuousAt hiF
    have localcut : ∀ᶠ y in 𝓝 x,e.symm (z+A (f y,y))∈range H.cut.inclusion := by
      filter_upwards [Do.mem_nhds Xd,openLo,openHi] with y Y L H
      exact (DR Y (L.trans H)).2.2 L H
    obtain ⟨S,sg⟩ := H.actualS1_same_visible_old_cut_height_has_smooth_positive_physical_conormal
      q A z f x fcX (chart _ FX) localcut ⟨(V _ FX).1.le,(V _ FX).2⟩
    exact ⟨S.differentiableAt (by simp),fun v T=>(sg v ⟨T.1.le,T.2⟩).le⟩
  · filter_upwards [lr,room] with x C R E
    exact ⟨C.1.differentiableAt (by simp),fun v=>(face x E C.1 C.2 (R E).1 (R E).2 v).1⟩
  · filter_upwards [lr,room] with x C R E
    exact ⟨C.2.differentiableAt (by simp),fun v=>(face x E C.1 C.2 (R E).1 (R E).2 v).2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_visible_graph_actual_old_cut_and_face_readings_exclude_original_turn