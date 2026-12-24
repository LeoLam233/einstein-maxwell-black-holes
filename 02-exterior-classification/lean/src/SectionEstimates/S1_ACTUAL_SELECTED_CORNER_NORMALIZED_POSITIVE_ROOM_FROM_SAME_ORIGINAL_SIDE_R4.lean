import TOD4_TOD5_S1_ACTUAL_SELECTED_CORNER_TRUE_TWO_DISTINCT_NORMALIZED_UNIT_HEIGHT_JETS_R5_B
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SIGN_CYLINDER_R7
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_TRACE_GERMS_R6
import TOD4_TOD5_S1_ACTUAL_RETAINED_LORENTZ_FRAME_COMPARES_TRUE_ORIGINAL_CONES_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

set_option maxHeartbeats 3200000 in
/-- After the actual retained affine frame change, the genuine
selected positive spatial gap has a single native convex vertical
room. Both original physical sheet equations are read on that room,
and its actual vertical is future timelike. The room excludes the
opposite labelled branch rather than requiring the corner itself
to be an interior point of the positive gap. -/
theorem actualS1_same_selected_corner_positive_gap_pays_normalized_physical_room
    (D : H.OriginalOneSideCornerJetBox p)
    (A : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel) (k : ℝ) (k0 : 0<k)
    (J : SpaceModel≃L[ℝ]SpaceModel) (c : SpaceModel→L[ℝ]ℝ)
    (track : ∀ t x,A.symm (D.frame (t,x))=(k*t+c x,J x))
    (F : ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p)
      (extChartAt STModel p p) (A (1,0))) :
    let lo := fun x=>k*D.lowerSpatialContinuation (J.symm x)+c (J.symm x)
    let hi := fun x=>k*D.upperSpatialContinuation (J.symm x)+c (J.symm x)
    let e := extChartAt STModel p
    let z := e p
    lo 0=0 ∧ hi 0=0 ∧ ContDiffAt ℝ ∞ lo 0 ∧ ContDiffAt ℝ ∞ hi 0 ∧
    ∃ U : Set (SpaceModel×ℝ),IsOpen U ∧
      (∀ y∈U,let q := e.symm (z+A (y.2,y.1))
        (q∈H.outside ↔ lo y.1<y.2∧y.2<hi y.1) ∧
        (q∈H.HplusClosed ↔ y.2=hi y.1) ∧ (q∈H.HminusClosed ↔ y.2=lo y.1)) ∧
      (∀ y∈U,z+A (y.2,y.1)∈e.target) ∧
      (∀ y : SpaceModel,∀ t u : ℝ,(y,t)∈U→(y,u)∈U→Icc t u⊆{s : ℝ | (y,s)∈U}) ∧
      (∀ y∈U,ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p)
        (z+A (y.2,y.1)) (A (1,0))) ∧
      ∀ᶠ x in 𝓝 (0:SpaceModel),lo x<hi x→(x,lo x)∈U ∧ (x,hi x)∈U := by
  intro lo hi e z
  have hp := D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  have hz : D.timeActualLip 0=0 := by
    unfold timeActualLip
    rw [D.spatialActualLip_zero,D.hp0]
  have zeroHi : D.upperSpatialContinuation 0=0 := by
    simpa only [D.spatialActualLip_zero,hz] using hp.1.symm
  have zeroLo : D.lowerSpatialContinuation 0=0 := by
    simpa only [D.spatialActualLip_zero,hz] using hp.2.symm
  have l0 : lo 0=0 := by simp [lo,zeroLo]
  have h0 : hi 0=0 := by simp [hi,zeroHi]
  obtain ⟨L,P⟩ := D.same_box_center_continuations_have_original_first_jet
  have LC : ContDiffAt ℝ ∞ lo 0 := by
    have LL : ContDiffAt ℝ ∞ D.lowerSpatialContinuation (J.symm 0) := by
      rw [map_zero]; exact P.1
    exact (contDiffAt_const.mul (LL.comp _ J.symm.contDiff.contDiffAt)).add
      (c.contDiff.contDiffAt.comp _ J.symm.contDiff.contDiffAt)
  have HC : ContDiffAt ℝ ∞ hi 0 := by
    have LL : ContDiffAt ℝ ∞ D.upperSpatialContinuation (J.symm 0) := by
      rw [map_zero]; exact L.1
    exact (contDiffAt_const.mul (LL.comp _ J.symm.contDiff.contDiffAt)).add
      (c.contDiff.contDiffAt.comp _ J.symm.contDiff.contDiffAt)
  refine ⟨l0,h0,LC,HC,?_⟩
  let θ : SpaceModel×ℝ→ℝ×SpaceModel := fun v=>((v.2-c (J.symm v.1))/k,J.symm v.1)
  let φ : SpaceModel×ℝ→SpaceTimeModel := fun v=>z+A (v.2,v.1)
  let B := Ioo (-D.d) D.d ×ˢ ball (0:SpaceModel) D.R
  have θC : Continuous θ := (continuous_snd.sub (c.continuous.comp (J.symm.continuous.comp continuous_fst))
    |>.div_const k).prodMk (J.symm.continuous.comp continuous_fst)
  have θ0 : θ 0=0 := by simp [θ]
  have φC : Continuous φ := continuous_const.add (A.continuous.comp (continuous_snd.prodMk continuous_fst))
  have φ0 : φ 0=z := by simp [φ,←Prod.zero_eq_mk]
  have eq (v : SpaceModel×ℝ) : A (v.2,v.1)=D.frame (θ v) := by
    apply A.symm.injective
    rw [A.symm_apply_apply]
    change (v.2,v.1)=A.symm (D.frame ((v.2-c (J.symm v.1))/k,J.symm v.1))
    rw [track,J.apply_symm_apply]
    apply Prod.ext
    · change v.2=k*((v.2-c (J.symm v.1))/k)+c (J.symm v.1)
      rw [mul_comm k,div_mul_cancel₀ _ k0.ne',sub_add_cancel]
    · rfl
  let G := coordTensor H.g p
  let V := writtenTime H.timeDirection p
  let v := A (1,0)
  have Z : z∈e.target := e.map_source (mem_extChartAt_source p)
  have Znh := (isOpen_extChartAt_target p).mem_nhds Z
  have cone : ChartCone G e.target V :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
      H.timelike_direction p Subset.rfl
  have Gc : ContinuousAt (chartB G) z :=
    (actualChartB_smooth H.g H.g_smooth p).continuousOn.continuousAt Znh
  have Vc : ContinuousAt V z := cone.continuous.continuousAt Znh
  have tC : ContinuousAt (fun y=>chartB G y v v) z :=
    (Gc.clm_apply continuousAt_const).clm_apply continuousAt_const
  have fC : ContinuousAt (fun y=>chartB G y v (V y)) z :=
    (Gc.clm_apply continuousAt_const).clm_apply Vc
  have Vorig : ∀ᶠ y in 𝓝 z,ChartTimelike G V y v := by
    filter_upwards [tC.tendsto.eventually (Iio_mem_nhds F.1),
      fC.tendsto.eventually (Iio_mem_nhds F.2)] with y A B
    exact ⟨A,B⟩
  have b0 : (0:ℝ×SpaceModel)∈B := ⟨⟨neg_lt_zero.mpr D.d_pos,D.d_pos⟩,mem_ball_self D.R_pos⟩
  have Bo : IsOpen B := isOpen_Ioo.prod isOpen_ball
  have θN : Tendsto θ (𝓝 (0:SpaceModel×ℝ)) (𝓝 (0:ℝ×SpaceModel)) := by
    rw [←θ0]
    exact (θC.continuousAt : ContinuousAt θ (0:SpaceModel×ℝ)).tendsto
  have φN : Tendsto φ (𝓝 (0:SpaceModel×ℝ)) (𝓝 z) := by
    simpa only [φ0] using (φC.continuousAt : ContinuousAt φ (0:SpaceModel×ℝ)).tendsto
  obtain ⟨r,r0,tube⟩ := Metric.eventually_nhds_iff.mp
    ((θN.eventually (Bo.mem_nhds b0)).and (φN.eventually Vorig))
  obtain ⟨d,d0,h,hp0,Read⟩ := D.same_box_continued_gap_has_original_side_sign_on_common_cylinder
  let E := originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let g := E.symm∘J.symm
  let K := g ⁻¹' (ball 0 d ×ˢ Ioo (-h) h)
  have Ko : IsOpen K := (isOpen_ball.prod isOpen_Ioo).preimage (E.symm.continuous.comp J.symm.continuous)
  have K0 : 0∈K := by
    change E.symm (J.symm 0)∈ball 0 d ×ˢ Ioo (-h) h
    rw [map_zero,map_zero]
    exact ⟨mem_ball_self d0,⟨neg_lt_zero.mpr hp0,hp0⟩⟩
  obtain ⟨W,WW,Wo,W0⟩ := _root_.mem_nhds_iff.mp (((LC.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by decide)).and ((HC.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by decide)))
  let X := (W∩K)∩ball (0:SpaceModel) r
  have Xo : IsOpen X := (Wo.inter Ko).inter isOpen_ball
  have X0 : 0∈X := ⟨⟨W0,K0⟩,mem_ball_self r0⟩
  have Cl : ContinuousOn lo X := fun x Y=>(WW Y.1.1).1.continuousAt.continuousWithinAt
  have Ch : ContinuousOn hi X := fun x Y=>(WW Y.1.1).2.continuousAt.continuousWithinAt
  let Y := X∩{x | lo x<hi x}
  have Yo : IsOpen Y := (Cl.prodMk Ch).isOpen_inter_preimage Xo (isOpen_lt continuous_fst continuous_snd)
  let O := Y×ˢ Ioo (-r) r
  have Oo : IsOpen O := Yo.prod isOpen_Ioo
  have tube' (x : SpaceModel×ℝ) (X : x∈O) : θ x∈B ∧ ChartTimelike G V (φ x) v := by
    apply tube
    rw [dist_zero_right,Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp X.1.1.2) (abs_lt.mpr X.2)
  have gap (x : SpaceModel) (X : x∈Y) :
      D.upperSpatialContinuation (J.symm x)=D.bPlus (J.symm x) ∧
      D.lowerSpatialContinuation (J.symm x)=D.bMinus (J.symm x) := by
    let y := g x
    have hK : y∈ball (0:OriginalCornerTransversePlane D.axis) d ×ˢ Ioo (-h) h := X.1.1.2
    have yread : (y.1:SpaceModel)+y.2 • D.axis=J.symm x := E.apply_symm_apply _
    have C := Read y.1 hK.1 y.2 hK.2
    rw [yread] at C
    have hg : 0<D.actualContinuationGap (J.symm x) := by
      have h := X.2
      change k*D.lowerSpatialContinuation (J.symm x)+c (J.symm x)<
        k*D.upperSpatialContinuation (J.symm x)+c (J.symm x) at h
      exact sub_pos.mpr ((mul_lt_mul_iff_of_pos_left k0).mp ((add_lt_add_iff_right _).mp h))
    exact C.2 (C.1.mp hg)
  refine ⟨O,Oo,?_,?_,?_,?_,?_⟩
  · intro y Y
    have fix := D.actual (θ y) (tube' y Y).1
    have Hg := gap y.1 Y.1
    have lEq : D.bMinus (J.symm y.1)=D.lowerSpatialContinuation (J.symm y.1) := Hg.2.symm
    have hEq : D.bPlus (J.symm y.1)=D.upperSpatialContinuation (J.symm y.1) := Hg.1.symm
    change (_ ∧ _ ∧ _) at fix
    change ((_ ↔ lo y.1<y.2∧y.2<hi y.1) ∧ (_ ↔ y.2=hi y.1) ∧ (_ ↔ y.2=lo y.1))
    rw [eq y]
    have K : 0<k := k0
    have pos : lo y.1<y.2∧y.2<hi y.1 ↔ D.bMinus (θ y).2<(θ y).1 ∧ (θ y).1<D.bPlus (θ y).2 := by
      change (_ ↔ D.bMinus (J.symm y.1)<(y.2-c (J.symm y.1))/k ∧
        (y.2-c (J.symm y.1))/k<D.bPlus (J.symm y.1))
      rw [lEq,hEq,lt_div_iff₀ K,div_lt_iff₀ K]
      dsimp only [lo,hi]
      constructor <;> intro H <;> constructor <;> nlinarith only [H.1,H.2]
    have low : y.2=lo y.1 ↔ (θ y).1=D.bMinus (θ y).2 := by
      change (_ ↔ (y.2-c (J.symm y.1))/k=D.bMinus (J.symm y.1))
      rw [lEq,div_eq_iff k0.ne']
      unfold lo
      constructor <;> intro H <;> nlinarith only [H]
    have high : y.2=hi y.1 ↔ (θ y).1=D.bPlus (θ y).2 := by
      change (_ ↔ (y.2-c (J.symm y.1))/k=D.bPlus (J.symm y.1))
      rw [hEq,div_eq_iff k0.ne']
      unfold hi
      constructor <;> intro H <;> nlinarith only [H]
    exact ⟨fix.1.trans pos.symm,fix.2.1.trans high.symm,fix.2.2.trans low.symm⟩
  · intro y Y
    rw [eq y]
    exact D.chart (tube' y Y).1
  · intro x s t S T u U
    exact ⟨S.1,S.2.1.trans_le U.1,U.2.trans_lt T.2.2⟩
  · exact fun y Y=>(tube' y Y).2
  · have loT : ∀ᶠ x in 𝓝 (0:SpaceModel),lo x∈Ioo (-r) r :=
      LC.continuousAt.tendsto.eventually (l0.symm ▸ isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr r0,r0⟩)
    have hiT : ∀ᶠ x in 𝓝 (0:SpaceModel),hi x∈Ioo (-r) r :=
      HC.continuousAt.tendsto.eventually (h0.symm ▸ isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr r0,r0⟩)
    filter_upwards [Xo.mem_nhds X0,loT,hiT] with x X L H G
    exact ⟨⟨⟨X,G⟩,L⟩,⟨⟨X,G⟩,H⟩⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_same_selected_corner_positive_gap_pays_normalized_physical_room
