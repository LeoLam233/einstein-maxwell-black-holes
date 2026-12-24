import TOD4_GRAPH_APPENDIX_ACTUAL_ROUGH_SIGNED_EQUATION
import TOD4_GRAPH_ACTUAL_WEAK_DIFFERENCE_QUOTIENT_R2

/-! Localization of the signed weak Euler--Lagrange equality to
the same physical Euclidean graph box. Compactness pays the
original flux and source; exterior values play no role. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_compact_weak_rough_input
    (F : SpaceModel→Ix3→ℝ) (G : SpaceModel→ℝ)
    (z : SpaceModel) (r R : ℝ) (hr : r<R)
    (hF : ∀ i,IntegrableOn (fun x=>F x i) (closedBall z R) volume)
    (hG : IntegrableOn G (closedBall z R) volume)
    (hEq : ∀ ψ : SpaceModel→ℝ,ContDiff ℝ ∞ ψ → tsupport ψ⊆ball z R →
      (∫ x,stationaryGraphWeakIntegrand F G ψ x)=0) :
    ∀ ψ : SpaceModel→ℝ,∀ L : NNReal,LipschitzWith L ψ →
    tsupport ψ⊆closedBall z r →
      Integrable (stationaryGraphWeakIntegrand F G ψ) volume ∧
      (∫ x,stationaryGraphWeakIntegrand F G ψ x)=0 := by
  classical
  let U := closedBall z R
  let F' := fun (i : Ix3)=>U.indicator (fun x=>F x i)
  let G' := U.indicator G
  have m : MeasurableSet U := measurableSet_closedBall
  have IF (i : Ix3) : Integrable (F' i) volume := (integrable_indicator_iff m).2 (hF i)
  have IG : Integrable G' volume := (integrable_indicator_iff m).2 hG
  let J := fun (ψ : SpaceModel→ℝ) x=>
    (∑ i : Ix3,F' i x*fderiv ℝ ψ x (endUnitAxis i))+G' x*ψ x
  have read (ψ : SpaceModel→ℝ) (s : tsupport ψ⊆U) :
      J ψ=stationaryGraphWeakIntegrand F G ψ := by
    funext x
    by_cases hx : x∈U
    · simp only [J,F',G',indicator_of_mem hx,stationaryGraphWeakIntegrand]
    · have v : ψ x=0 := image_eq_zero_of_notMem_tsupport (fun a=>hx (s a))
      have d : fderiv ℝ ψ x=0 := image_eq_zero_of_notMem_tsupport
        (fun a=>hx (s (tsupport_fderiv_subset ℝ a)))
      simp only [J,stationaryGraphWeakIntegrand,v,d,_root_.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  have hS (ψ : SpaceModel→ℝ) (hψ : ContDiff ℝ ∞ ψ) (hSup : tsupport ψ⊆ball z R) :
      (∫ x,J ψ x)=0 := by
    rw [read ψ (hSup.trans ball_subset_closedBall)]
    exact hEq ψ hψ hSup
  intro ψ L hψ supp
  obtain ⟨B,p⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hψ.continuous.continuousOn
  have bψ (x : SpaceModel) : |ψ x|≤max B 0 := by
    by_cases hx : x∈closedBall z r
    · exact (by simpa only [Real.norm_eq_abs] using p x hx : |ψ x|≤B).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun q=>hx (supp q)),abs_zero]
      exact le_max_right _ _
  have zero (x : SpaceModel) (hx : r<‖x-z‖) : ψ x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>hx.not_ge (by
      simpa only [mem_closedBall,dist_eq_norm] using supp h))
  have WE : (∫ x,J ψ x)=0 := actualGraph_rough_test_same_signed_equation
    endUnitAxis F' IF G' IG z hr hS ψ L (max B 0) hψ bψ zero
  have iF (i : Ix3) : Integrable (fun x=>F' i x*fderiv ℝ ψ x (endUnitAxis i)) volume := by
    apply ((IF i).abs.mul_const ((L:ℝ)*‖endUnitAxis i‖)).mono'
    · exact (IF i).aestronglyMeasurable.mul (measurable_fderiv_apply_const ℝ ψ _).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul,Real.norm_eq_abs (F' i x)]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hψ) (norm_nonneg _))) (abs_nonneg _)
  have iG : Integrable (fun x=>G' x*ψ x) volume := by
    apply (IG.abs.mul_const (max B 0)).mono' (IG.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable)
    filter_upwards with x
    change ‖G' x*ψ x‖≤|G' x| *max B 0
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (bψ x) (abs_nonneg _)
  have iJ : Integrable (J ψ) volume := (integrable_finsetSum _ (fun i _=>iF i)).add iG
  rw [read ψ (supp.trans (closedBall_subset_closedBall hr.le))] at iJ WE
  exact ⟨iJ,WE⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_compact_weak_rough_input
