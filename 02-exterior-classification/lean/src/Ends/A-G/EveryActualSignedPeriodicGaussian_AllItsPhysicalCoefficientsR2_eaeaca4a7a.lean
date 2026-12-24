import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_FOUR_ORIGINAL_GAUSSIAN_NULL_COORDINATES_READ_THE_SIGNED_TRANSVERSE_EXPONENTIAL_RADIUS_AND_BOTH_HORIZON_LABELS_ON_A_RADIALLY_CONVEX_OPEN_ROOM_R2
import TOD2_CORNER_GNC_ACTUAL_COMPLETE_COEFFICIENT_SYNTHETIC_CORNER_R10
open Set Filter Function Topology TopologicalSpace Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge
noncomputable section
set_option maxHeartbeats 0

/-- The actual signed source, not a copied annular model, supplies the
compact single-period block. Its mean part reads r=κAB/2 also across
the two axes. The logarithm is required only in the positive quadrant.
The resulting U is common to *all* tensor entries at this material label. -/
theorem the_same_native_v_r_and_physical_label_box_produces_one_period_compact_angular_subblock_and_one_whole_corner_room_for_every_time_flat_coefficient
    (δ P κ:ℝ)(dp:0<δ)(pp:0<P)(kp:0<κ)(O:Set (ℝ×ℝ))(op:IsOpen O)(b:ℝ×ℝ)(bo:b∈O):
    let K:=actualSingleNullCollarRead
    let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
    let zero:=b.1 • eAxis 2 + b.2 • eAxis 3
    ∃U:Opens SpaceTimeModel,zero∈U ∧
      (∀z∈U,0<z 0→0<z 1→gncActualLogQuadrant κ z∈W) ∧
      MapsTo (gncActualMeanSmoothQuadrantCore κ) U W ∧
      (∀z∈U,∀t∈Icc (0:ℝ) 1,z+(t-1) • ((axisRead 0 z) • eAxis 0)∈U) ∧
      ∀f:SpaceTimeModel→ℝ,(∀n:ℕ,gncActualTimeFlatOrder W n f)→
        (∀z∈W,f (z+P • eAxis 0)=f z)→
        ContDiffOn ℝ ∞ (gncActualCompletedCornerCoefficient κ P f) U:=by
  intro K W zero
  obtain ⟨ε,ep,es⟩:=Metric.isOpen_iff.mp op b bo
  let E:=ℝ×(ℝ×(ℝ×ℝ))
  let J:E→SpaceTimeModel:=fun v=>v.2.1 • eAxis 0+v.1 • eAxis 1+v.2.2.1 • eAxis 2+v.2.2.2 • eAxis 3
  have Jc:Continuous J:=by dsimp [J];fun_prop
  have kj(v:E):K (J v)=v:=by
    ext <;> simp [K,J,actualSingleNullCollarRead,axisRead,eAxis]
  have jk(z:SpaceTimeModel):J (K z)=z:=by
    ext i;fin_cases i <;> simp [K,J,actualSingleNullCollarRead,axisRead,eAxis]
  let rc:=δ/2;let ac:=ε/2
  let S:=K ⁻¹' (Icc (-rc) rc×ˢ((univ:Set ℝ)×ˢMetric.closedBall b ac))
  have angles:Metric.closedBall b ac⊆O:=by
    intro v hv;apply es;exact (Metric.mem_closedBall.mp hv).trans_lt (half_lt_self ep)
  have inc:S⊆W:=by
    intro z hz;exact ⟨⟨lt_of_lt_of_le (by dsimp [rc];linarith) hz.1.1,lt_of_le_of_lt hz.1.2 (by dsimp [rc];linarith)⟩,mem_univ _,angles hz.2.2⟩
  obtain ⟨ax,sg,wo,_⟩:=the_native_reading_of_velocity_radius_and_both_generator_labels_gives_a_genuine_radially_convex_open_room_for_the_same_gaussian_null_chart δ dp ((univ:Set ℝ)×ˢO) (isOpen_univ.prod op)
  have kt(z:SpaceTimeModel)(t:ℝ):K (z+t • eAxis 0)=((K z).1,(K z).2.1+t,(K z).2.2):=by
    rw [map_add,map_smul,ax];ext <;> simp [smul_eq_mul]
  have ST(z)(hz:z∈S)(t:ℝ):z+t • eAxis 0∈S:=by
    change K (z+t • eAxis 0)∈(Icc (-rc) rc×ˢ((univ:Set ℝ)×ˢMetric.closedBall b ac));rw [kt];exact ⟨hz.1,mem_univ _,hz.2.2⟩
  have WT(z)(hz:z∈W)(t:ℝ):z+t • eAxis 0∈W:=by
    change K (z+t • eAxis 0)∈(Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO));rw [kt];exact ⟨hz.1,mem_univ _,hz.2.2⟩
  let cage:=Icc (-rc) rc×ˢ(Icc 0 P×ˢMetric.closedBall b ac)
  have period:{z∈S|axisRead 0 z∈Icc 0 P}=J '' cage:=by
    ext z;constructor
    · rintro ⟨hs,ht⟩
      exact ⟨K z,⟨hs.1,ht,hs.2.2⟩,jk z⟩
    · rintro ⟨v,hv,rfl⟩
      change ((K (J v)).1∈Icc (-rc) rc ∧ (K (J v)).2.1∈univ ∧ (K (J v)).2.2∈Metric.closedBall b ac) ∧ (K (J v)).2.1∈Icc 0 P
      rw [kj];exact ⟨⟨hv.1,mem_univ _,hv.2.2⟩,hv.2.1⟩
  have compact:IsCompact {z∈S|axisRead 0 z∈Icc 0 P}:=by
    rw [period];exact (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall b ac))).image Jc
  have seg(z)(hs:z∈{w∈S|axisRead 0 w∈Icc 0 P}):MapsTo (gncActualRadialSegment z) (Icc (0:ℝ) 1) {w∈S|axisRead 0 w∈Icc 0 P}:=by
    intro t ht;change (((K _).1∈Icc (-rc) rc ∧ (K _).2.1∈univ ∧ (K _).2.2∈Metric.closedBall b ac) ∧ (K _).2.1∈Icc 0 P)
    rw [sg];refine ⟨⟨?_,mem_univ _,hs.1.2.2⟩,hs.2⟩
    have both:|(K z).1|≤rc:=abs_le.mpr hs.1.1
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans both
  let R:SpaceTimeModel→ℝ:=fun z=>κ*axisRead 0 z*axisRead 1 z/2
  let Z:Set SpaceTimeModel:={z| |axisRead 0 z|<1 ∧ |axisRead 1 z|<1 ∧ |R z|<rc ∧ (K z).2.2∈Metric.ball b ac}
  have zo:IsOpen Z:=by
    have rr:Continuous (fun z=>|R z|):=by dsimp [R];fun_prop
    exact (isOpen_lt (axisRead 0).continuous.abs continuous_const).inter
      ((isOpen_lt (axisRead 1).continuous.abs continuous_const).inter
        ((isOpen_lt rr continuous_const).inter (Metric.isOpen_ball.preimage (continuous_snd.comp (continuous_snd.comp K.continuous)))))
  let U:Opens SpaceTimeModel:=⟨Z,zo⟩
  have uz:zero∈U:=by
    change zero∈Z;simp [zero,Z,R,K,actualSingleNullCollarRead,axisRead,eAxis,rc,ac,half_pos dp,half_pos ep]
  have KL(z:SpaceTimeModel):K (gncActualLogQuadrant κ z)=(R z,Real.log (axisRead 0 z)/κ,(K z).2.2):=by
    ext <;> simp [K,R,gncActualLogQuadrant,actualSingleNullCollarRead,axisRead,eAxis]
  have KC(z:SpaceTimeModel):K (gncActualMeanSmoothQuadrantCore κ z)=(R z,0,(K z).2.2):=by
    ext <;> simp [K,R,gncActualMeanSmoothQuadrantCore,actualSingleNullCollarRead,axisRead,eAxis]
  have sub(z)(hz:z∈U):gncActualLogQuadrant κ z∈S:=by
    change K (gncActualLogQuadrant κ z)∈(Icc (-rc) rc×ˢ((univ:Set ℝ)×ˢMetric.closedBall b ac));rw [KL]
    exact ⟨abs_le.mp hz.2.2.1.le,mem_univ _,Metric.ball_subset_closedBall hz.2.2.2⟩
  have core:MapsTo (gncActualMeanSmoothQuadrantCore κ) U W:=by
    intro z hz;apply inc;change K (gncActualMeanSmoothQuadrantCore κ z)∈(Icc (-rc) rc×ˢ((univ:Set ℝ)×ˢMetric.closedBall b ac));rw [KC]
    exact ⟨abs_le.mp hz.2.2.1.le,mem_univ _,Metric.ball_subset_closedBall hz.2.2.2⟩
  have bound(z)(hz:z∈U):z 0≤1 ∧ z 1≤1:=
    ⟨(le_abs_self (z 0)).trans hz.1.le,(le_abs_self (z 1)).trans hz.2.1.le⟩
  refine ⟨U,uz,fun z hz _ _=>inc (sub z hz),core,?_,?_⟩
  · intro z hz t ht
    let z':=z+(t-1) • (axisRead 0 z • eAxis 0)
    have ks:K z'=((K z).1,t*(K z).2.1,(K z).2.2):=by
      change K (_+_)=_;rw [map_add,map_smul,map_smul,ax];ext <;> simp [K,actualSingleNullCollarRead,axisRead,eAxis,smul_eq_mul] <;>ring
    have a0:axisRead 0 z'=t*axisRead 0 z:=congrArg (fun v:E=>v.2.1) ks
    have a1:axisRead 1 z'=axisRead 1 z:=congrArg Prod.fst ks
    have ar:R z'=t*R z:=by dsimp [R];rw [a0,a1];ring
    have small(v:ℝ):|t*v|≤|v|:=by
      rw [abs_mul,abs_of_nonneg ht.1];exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    change |axisRead 0 z'|<1 ∧ |axisRead 1 z'|<1 ∧ |R z'|<rc ∧ (K z').2.2∈Metric.ball b ac
    rw [a0,a1,ar,ks];exact ⟨(small _).trans_lt hz.1,hz.2.1,(small _).trans_lt hz.2.2.1,hz.2.2.2⟩
  · intro f jets per
    exact (gnc_actual_periodic_same_coefficient_completion_on_two_sided_room W S wo inc ST WT P pp κ kp compact seg f jets per U (fun z hz _ _=>sub z hz) core bound).1

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_native_v_r_and_physical_label_box_produces_one_period_compact_angular_subblock_and_one_whole_corner_room_for_every_time_flat_coefficient
