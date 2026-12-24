import TOD4_TOD5_S1_ACTUAL_NONLINEAR_TRUE_TEMPORAL_BOX_BUILDS_ITS_OWN_VISIBLE_WEAK_HEIGHT_FROM_ONE_RETAINED_OLD_CUT_R2
import TOD4_TOD5_S1_ACTUAL_THE_WEAK_HEIGHT_GOES_THROUGH_ITS_SAME_ORIGINAL_LABEL_ON_EACH_TRUE_SELECTED_CUT_FIBRE

open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2500000 in
/-- The true physical temporal chart produces its own continuous
weak height on the full relatively closed visible screen.
The derivative used by the retained old-cut argument is exactly
the original chart derivative of that product, not a substitute
product on the ambient unseparated DOC. -/
theorem ClassificationInput.actualS1_genuine_physical_temporal_product_builds_the_continuous_same_weak_graph_on_its_full_closed_visible_screen
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H a.val)
    (m : M) (p : SpaceModel) (r : ℝ) (J : Set ℝ) (Jo : IsOpen J)
    (e : SpaceModel×ℝ→SpaceTimeModel) (lo hi : SpaceModel→ℝ)
    (eS : ContDiffOn ℝ ∞ e (ball p r×ˢJ))
    (loC : ContinuousOn lo (ball p r)) (hiC : ContinuousOn hi (ball p r))
    (bounded : ∀ y∈ball p r,Ioo (lo y) (hi y)⊆J) :
    let E := extChartAt STModel m
    let U := ball p r×ˢJ
    let B : Set SpaceModel := {y | y∈ball p r∧lo y≤hi y}
    let γ (y : SpaceModel) (t : ℝ) := E.symm (e (y,t))
    (MapsTo e U E.target) →
    (∀ y∈B,∀ t∈Ioo (lo y) (hi y),γ y t∈H.outside ∧
      ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) (e (y,t)) (fderiv ℝ e (y,t) (0,1)))→
    ∃ w : B→ℝ,Continuous w ∧ ∀ y : B,
      lo y.val≤w y∧w y≤hi y.val ∧
      ∀ t∈Ioo (lo y.val) (hi y.val),∃ x : H.outside,x.val=γ y.val t ∧
        (x∈H.cutComponent a.val↔w y=t) ∧ (t<w y→x∈S₀.past) ∧ (w y<t→x∈S₀.future) := by
  intro E U B γ eT pay
  let f (q : ℝ×B) : SpaceModel×ℝ := (q.2.val,q.1)
  let V := {q : ℝ×B | q.1∈Ioo (lo q.2.val) (hi q.2.val)}
  have fC : Continuous f := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  have fU : MapsTo f V U := fun q Q=>⟨q.2.property.1,bounded q.2.val q.2.property.1 Q⟩
  let h := E.symm∘e∘f
  have hC : ContinuousOn h V := (continuousOn_extChartAt_symm m).comp
    ((eS.continuousOn.comp fC.continuousOn) fU) (fun q Q=>eT (fU Q))
  have loR : Continuous (lo∘(Subtype.val : B→SpaceModel)) :=
    continuousOn_iff_continuous_domRestrict.mp (loC.mono (fun _ Y=>Y.1))
  have hiR : Continuous (hi∘(Subtype.val : B→SpaceModel)) :=
    continuousOn_iff_continuous_domRestrict.mp (hiC.mono (fun _ Y=>Y.1))
  have room (y : B) (t : ℝ) (T : t∈Ioo (lo y.val) (hi y.val)) :
      γ y.val t∈E.source∧∃ v,HasDerivAt (fun s=>E (γ y.val s)) v t∧
        ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) (E (γ y.val t)) v := by
    have Uo : IsOpen U := isOpen_ball.prod Jo
    have Y : y.val∈ball p r := y.property.1
    have ξ : (y.val,t)∈U := ⟨Y,bounded y.val Y T⟩
    have F : e (y.val,t)∈E.target := eT ξ
    have E' : E (γ y.val t)=e (y.val,t) := E.right_inv F
    refine ⟨E.map_target F,fderiv ℝ e (y.val,t) (0,1),?_,?_⟩
    · let j (s : ℝ) : SpaceModel×ℝ := (y.val,s)
      have jD : HasDerivAt j (0,1) t := (hasDerivAt_const t y.val).prodMk (hasDerivAt_id t)
      have eD : HasFDerivAt e (fderiv ℝ e (y.val,t)) (j t) :=
        ((eS.contDiffAt (Uo.mem_nhds ξ)).differentiableAt (by simp)).hasFDerivAt
      have D : HasDerivAt (e∘j) (fderiv ℝ e (y.val,t) (0,1)) t := eD.comp_hasDerivAt t jD
      apply D.congr_of_eventuallyEq
      have jc : Continuous j := continuous_const.prodMk continuous_id
      have U' : ∀ᶠ s in 𝓝 t,j s∈U := jc.continuousAt.tendsto.eventually (Uo.eventually_mem ξ)
      exact U'.mono fun s X=>E.right_inv (eT X)
    · rw [E']
      exact (pay y.val y.property t T).2
  exact H.actualS1_true_nonlinear_temporal_window_constructs_its_visible_height_with_one_retained_original_cut
    a.val S₀ m h (lo∘Subtype.val) (hi∘Subtype.val) loR hiR (fun y=>y.property.2)
    (fun y t T=>(pay y.val y.property t T).1) hC room

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_genuine_physical_temporal_product_builds_the_continuous_same_weak_graph_on_its_full_closed_visible_screen

