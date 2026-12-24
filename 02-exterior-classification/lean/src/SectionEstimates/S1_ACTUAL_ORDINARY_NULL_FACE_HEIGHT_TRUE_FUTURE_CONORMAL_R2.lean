import TOD6_HORIZON_ACTUAL_CORNER_BOTH_HEIGHTS_CONORMAL_NULL_AT_GAP_R2
import TOD4_TOD5_S1_ACTUAL_RETAINED_LORENTZ_FRAME_COMPARES_TRUE_ORIGINAL_CONES_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1700000 in
/-- A null conormal to the very same physical written height has
positive derivative on its original timelike cone. Its sign is
forced by the retained future vertical, not by an orientation
of an independently chosen model normal. -/
theorem ClassificationInput.actualS1_same_native_null_height_conormal_nonnegative_on_true_future
    (H : ClassificationInput (M:=M) (S:=S)) (q : M)
    (A : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel)
    (h : SpaceModel→ℝ) (x : SpaceModel) (w : SpaceTimeModel)
    (W : w∈(extChartAt STModel q).target) :
    let G := coordTensor H.g q
    let V := writtenTime H.timeDirection q
    let L := normWedgeConormal A h x
    let K := chartGradient G L w
    ChartTimelike G V w (A (1,0)) →
    chartB G w K K=0 →
    ∀ v : ℝ×SpaceModel,ChartTimelike G V w (A v)→0≤v.1-fderiv ℝ h x v.2 := by
  intro G V L K T N v F
  let B := chartB G w
  let t := A (1,0)
  let I := ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  have zz : (0:SpaceTimeModel)+I w∈(extChartAt STModel q).target := by
    simpa only [I,ContinuousLinearEquiv.refl_apply,zero_add] using W
  obtain ⟨A0,Aread⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz q 0 w I zz
  have read (a b : SpaceTimeModel) : B a b= -(A0 a 0*A0 b 0)+∑ i : Ix3,A0 a i.succ*A0 b i.succ := by
    have C := Aread a b
    rw [nullFluxBoxMetric_bilinear] at C
    simpa only [I,ContinuousLinearEquiv.refl_apply,zero_add] using C
  have det : IsUnit (G w).det :=
    isUnit_iff_ne_zero.mpr (actualWritten_lorentz_det_negative H.g H.lorentz q W).ne
  have lc : ∀ a,L a=B a K := by
    intro a
    let P : SpaceTimeModel→L[ℝ]ℝ := originalCornerAmbientConormal A (fderiv ℝ h x)
    have e : L=⇑P := by funext a; rfl
    change L a=chartB G w a (chartGradient G L w)
    rw [chartGradient_pair _ _ _ _ det,e,P.hasFDerivAt.fderiv]
  have one : L t=1 := by
    change ((A.symm (A (1,0))).1-fderiv ℝ h x (A.symm (A (1,0))).2)=1
    rw [A.symm_apply_apply]
    simp
  have sym (a b : SpaceTimeModel) : B a b=B b a := chartB_symm H.g H.lorentz q w a b
  have Nt : B (-K) t<0 := by
    rw [map_neg,neg_apply,sym K t,←lc,one]
    norm_num
  have N0 : B (-K) (-K)≤0 := by
    simp only [map_neg,neg_apply,neg_neg]
    exact N.le
  let Q := (extChartAt STModel q).target
  have cone : ChartCone G Q V :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction
      q Subset.rfl
  have near : B (A v) t≤0 := ConverseGlue.actual_same_Lorentz_future_causal_pairing_is_nonpositive
    B A0 read (V w) (A v) t (cone.time w W) F.1.le F.2 T.1.le T.2
  have NZ : A v≠0 := by
    intro e
    have k := F.1
    rw [e,map_zero] at k
    exact (lt_irrefl (0:ℝ)) k
  have strict : B (A v) t<0 := lt_of_le_of_ne near (cone.pair_ne_zero W NZ F.1.le T.1)
  have P := ConverseGlue.actual_same_Lorentz_future_causal_pairing_is_nonpositive
    B A0 read t (A v) (-K) T.1 F.1.le strict N0 Nt
  have P0 : 0≤L (A v) := by
    rw [lc]
    simpa only [map_neg,neg_nonpos] using P
  change 0≤(A.symm (A v)).1-fderiv ℝ h x (A.symm (A v)).2 at P0
  rwa [A.symm_apply_apply] at P0

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_native_null_height_conormal_nonnegative_on_true_future
