import TOD4_TOD5_S1_ACTUAL_ORDINARY_HORIZON_LABEL_IS_THE_FULL_ORIGINAL_EXTERIOR_GERM_R2
import TOD4_TOD5_S1_ACTUAL_LABEL_INTRINSIC_RIM_CONTACTS_READ_ON_SAME_NORMALIZED_WEAK_HEIGHT_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
namespace ActualS1OriginalNormalizedCornerWeakRoom
variable {H : ClassificationInput (M:=M) (S:=S)} {a : H.outside} {p : M}

/-- At an ordinary endpoint, the very same physical vertical of
the normalized box tends to the prescribed original exterior
label, not merely to its ambient point. No such identification
is made at the double corner. -/
theorem actualS1_same_vertical_tends_to_both_original_ordinary_rim_labels
    (Q : ActualS1OriginalNormalizedCornerWeakRoom H p a)
    (x : SpaceModel) (gap : Q.lo x<Q.hi x)
    (ends : (x,Q.lo x)∈Q.U ∧ (x,Q.hi x)∈Q.U)
    (lplus lminus : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :
    let e := extChartAt STModel p
    let v := fun t=>e.symm (e p+Q.A (t,x))
    (lplus.point=v (Q.hi x) →
      lplus.point∈chronoFuture H.g H.timeDirection H.saturatedEnd →
      Tendsto v (𝓝[<] (Q.hi x)) lplus.germ) ∧
    (lminus.point=v (Q.lo x) →
      lminus.point∈chronoPast H.g H.timeDirection H.saturatedEnd →
      Tendsto v (𝓝[>] (Q.lo x)) lminus.germ) := by
  intro e v
  let w : ℝ→SpaceTimeModel := fun t=>e p+Q.A (t,x)
  have wc : Continuous w := continuous_const.add
    (Q.A.continuous.comp (continuous_id.prodMk continuous_const))
  have dom (t : ℝ) (T : t∈Icc (Q.lo x) (Q.hi x)) : (x,t)∈Q.U :=
    Q.line x (Q.lo x) (Q.hi x) ends.1 ends.2 T
  have VC (t : ℝ) (T : t∈Icc (Q.lo x) (Q.hi x)) : ContinuousAt v t := by
    have W : w t∈e.target := Q.chart (x,t) (dom t T)
    have E : ContinuousAt e.symm (w t) := (continuousOn_extChartAt_symm p).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds W)
    exact E.comp (wc.continuousAt (x:=t))
  have ext (t : ℝ) (T : t∈Ioo (Q.lo x) (Q.hi x)) : v t∈H.outside :=
    (Q.read (x,t) (dom t (Ioo_subset_Icc_self T))).1.mpr T
  have liftNear (t : ℝ) (T : t∈Icc (Q.lo x) (Q.hi x)) (L : Filter ℝ) (LT : L≤𝓝 t)
      (inside : ∀ᶠ s in L,v s∈H.outside) : Tendsto v L (𝓝[H.outside] (v t)) := by
    change Filter.map v L ≤ 𝓝 (v t) ⊓ 𝓟 H.outside
    exact le_inf ((VC t T).tendsto.mono_left LT) (Filter.le_principal_iff.mpr inside)
  constructor
  · intro L F
    have V : v (Q.hi x)∈H.HplusClosed := (Q.read _ ends.2).2.1.mpr rfl
    rw [H.actualS1_each_true_ordinary_label_is_full_exterior_germ
      (Or.inl ⟨V,by rwa [←L]⟩) lplus L]
    apply liftNear _ ⟨gap.le,le_rfl⟩ _ nhdsWithin_le_nhds
    have near : ∀ᶠ s in 𝓝[<] (Q.hi x),Q.lo x<s :=
      (show ∀ᶠ s in 𝓝 (Q.hi x),Q.lo x<s from Ioi_mem_nhds gap).filter_mono nhdsWithin_le_nhds
    filter_upwards [near,(self_mem_nhdsWithin : Iio (Q.hi x)∈𝓝[<] (Q.hi x))] with s S T
    exact ext s ⟨S,T⟩
  · intro L F
    have V : v (Q.lo x)∈H.HminusClosed := (Q.read _ ends.1).2.2.mpr rfl
    rw [H.actualS1_each_true_ordinary_label_is_full_exterior_germ
      (Or.inr ⟨V,by rwa [←L]⟩) lminus L]
    apply liftNear _ ⟨le_rfl,gap.le⟩ _ nhdsWithin_le_nhds
    have near : ∀ᶠ s in 𝓝[>] (Q.lo x),s<Q.hi x :=
      (show ∀ᶠ s in 𝓝 (Q.lo x),s<Q.hi x from Iio_mem_nhds gap).filter_mono nhdsWithin_le_nhds
    filter_upwards [near,(self_mem_nhdsWithin : Ioi (Q.lo x)∈𝓝[>] (Q.lo x))] with s S T
    exact ext s ⟨T,S⟩

end ActualS1OriginalNormalizedCornerWeakRoom
end
end EMClassification
#print axioms EMClassification.ActualS1OriginalNormalizedCornerWeakRoom.actualS1_same_vertical_tends_to_both_original_ordinary_rim_labels
