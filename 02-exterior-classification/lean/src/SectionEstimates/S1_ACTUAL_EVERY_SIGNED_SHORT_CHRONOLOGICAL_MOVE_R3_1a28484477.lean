import TOD4_TOD5_S1_ACTUAL_NATIVE_VERTICAL_IS_TRUE_TIMELIKE_PIECE_R2
import TOD4_TOD5_S1_ACTUAL_TRUE_LOCAL_SEPARATED_INVERSE_CHART_PRODUCES_ITS_OWN_NORMALIZED_VERTICAL_MOTION_WITH_ORIGINAL_PHYSICAL_VELOCITY_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- In an actual native room a short vertical subsegment becomes
a true TimelikePiece of the original metric under the actual
projection. The auxiliary observer used for its own clock is
future for the original observer. The time change is increasing. -/
theorem ClassificationInput.actualS1_true_vertical_native_subsegment_gives_original_chronology
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (p : M)
    (V : (x : M)→TVec x) (c : ℝ→X) (a b : ℝ) (ab : a<b)
    (inside : ∀ t∈Icc a b,π (c t)∈(extChartAt STModel p).source)
    (C : ContinuousOn (extChartAt STModel p∘π∘c) (Icc a b))
    (l : ℝ→ℝ) (positive : ∀ t∈Icc a b,0<l t)
    (future : ∀ t∈Icc a b,FutureTimelike H.g H.timeDirection (π (c t)) (V (π (c t))))
    (D : ∀ t∈Ioo a b,HasDerivAt (extChartAt STModel p∘π∘c)
      (l t • writtenTime V p (extChartAt STModel p (π (c t)))) t) :
    Chronological H.g H.timeDirection (π (c a)) (π (c b)) := by
  let e := extChartAt STModel p
  let h := b-a
  have h0 : 0<h := sub_pos.mpr ab
  let R (t : ℝ) := a+h*t
  let z := e∘π∘c∘R
  let w (t : ℝ) := (h*l (R t)) • writtenTime V p (z t)
  have RC : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  have RI (t : ℝ) (T : t∈Icc (0:ℝ) 1) : R t∈Icc a b := by
    have L := mul_nonneg h0.le T.1
    have U := mul_le_of_le_one_right h0.le T.2
    refine ⟨by dsimp only [R]; linarith only [L],?_⟩
    dsimp only [R,h] at *
    linarith only [U]
  have RJ (t : ℝ) (T : t∈Ioo (0:ℝ) 1) : R t∈Ioo a b := by
    have L := mul_pos h0 T.1
    have U := mul_lt_of_lt_one_right h0 T.2
    refine ⟨by dsimp only [R]; linarith only [L],?_⟩
    dsimp only [R,h] at *
    linarith only [U]
  have Zc : ContinuousOn z (Icc 0 1) := C.comp RC.continuousOn (fun t T=>RI t T)
  have Zt : MapsTo z (Icc 0 1) e.target := fun t T=>e.map_source (inside (R t) (RI t T))
  have Zd (t : ℝ) (T : t∈Ioo (0:ℝ) 1) : HasDerivAt z (w t) t := by
    have A : HasDerivAt R h t := by
      simpa only [R,mul_one,id_eq] using ((hasDerivAt_id t).const_mul h).const_add a
    have B := (D (R t) (RJ t T)).scomp t A
    simpa only [z,w,Function.comp_def,smul_smul] using B
  have good (t : ℝ) (T : t∈Ioo (0:ℝ) 1) :
      FutureTimelike H.g H.timeDirection (e.symm (z t))
        (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (z t) (w t)) := by
    have rt := RI t (Ioo_subset_Icc_self T)
    have S := inside (R t) rt
    have Z : e.symm (z t)=π (c (R t)) := e.left_inv S
    have V0 := future (R t) rt
    have P : 0<h*l (R t) := mul_pos h0 (positive (R t) rt)
    have native : mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (z t) (writtenTime V p (z t)) =
        V (e.symm (z t)) := writtenTime_read V p _ (Zt (Ioo_subset_Icc_self T))
    have A := (chartTimelike_iff H.g H.timeDirection p (z t) (Zt (Ioo_subset_Icc_self T)) (w t))
    have J : ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p) (z t)
        (writtenTime V p (z t)) := by
      apply (chartTimelike_iff H.g H.timeDirection p (z t) (Zt (Ioo_subset_Icc_self T)) _).mpr
      rw [native,Z]
      exact V0
    apply A.mp
    change chartB _ _ ((h*l (R t)) • _) ((h*l (R t)) • _)<0 ∧
      chartB _ _ ((h*l (R t)) • _) _<0
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact ⟨mul_neg_of_pos_of_neg P (mul_neg_of_pos_of_neg P J.1),mul_neg_of_pos_of_neg P J.2⟩
  have E0 : R 0=a := by simp [R]
  have E1 : R 1=b := by dsimp [R,h]; ring
  have A0 : e.symm (z 0)=π (c a) := by
    change e.symm (e (π (c (R 0))))=_
    rw [E0,e.left_inv (inside a ⟨le_rfl,ab.le⟩)]
  have A1 : e.symm (z 1)=π (c b) := by
    change e.symm (e (π (c (R 1))))=_
    rw [E1,e.left_inv (inside b ⟨ab.le,le_rfl⟩)]
  have L := actualTimelikePiece_of_inverseChart H.g H.timeDirection p z w Zc Zt Zd good
  rw [A0,A1] at L
  exact Relation.TransGen.single L

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_vertical_native_subsegment_gives_original_chronology

