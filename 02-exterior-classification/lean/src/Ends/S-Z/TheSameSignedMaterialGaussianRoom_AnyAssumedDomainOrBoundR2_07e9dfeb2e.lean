import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_PERIODIC_GAUSSIAN_COEFFICIENT_CONVERGES_TO_ITS_OWN_NATIVE_SHEET_WITH_ALL_SCALED_WORDS_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_FOUR_ORIGINAL_GAUSSIAN_NULL_COORDINATES_READ_THE_SIGNED_TRANSVERSE_EXPONENTIAL_RADIUS_AND_BOTH_HORIZON_LABELS_ON_A_RADIALLY_CONVEX_OPEN_ROOM_R2
import TOD2_CORNER_GNC_ACTUAL_COMPLETE_COEFFICIENT_SYNTHETIC_CORNER_R10
open Set Filter Function Topology TopologicalSpace Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge Tod4
noncomputable section
set_option maxHeartbeats 0

/-- The reference compact set is the original time-zero radial and angular slab.
No upper bound on the actual time or on the time of its dilated image is used. -/
theorem the_actual_signed_material_Gaussian_end_itself_has_one_smaller_angular_disk_with_uniform_periodic_bounds_and_linear_near_horizon_convergence_of_every_native_word_at_all_real_times
    (δ P:ℝ)(dp:0<δ)(pp:0<P)(O:Set (ℝ×ℝ))(op:IsOpen O)(b:ℝ×ℝ)(bo:b∈O):
    let K:=actualSingleNullCollarRead
    let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
    ∃rc>0,∃ac>0,Metric.closedBall b ac⊆O ∧
      let V:=K ⁻¹' (Ioo (-rc) rc×ˢ((univ:Set ℝ)×ˢMetric.ball b ac))
      (∀f:SpaceTimeModel→ℝ,ContinuousOn f W→(∀z∈W,f (z+P • eAxis 0)=f z)→
        ∃B:ℝ,∀z∈V,|f z|≤B) ∧
      ∀f:SpaceTimeModel→ℝ,ContDiffOn ℝ ∞ f W→(∀z∈W,f (z+P • eAxis 0)=f z)→
        (∀n:ℕ,gncActualTimeFlatOrder W n f)→∀I:List Ix4,
          ∃B≥0,∀ε∈Ioo (0:ℝ) 1,∀z∈V,
            |gncActualOrdinaryWord I (f∘actualNHDilation ε) z-
             gncActualOrdinaryWord I (f∘actualNHReferenceRadialScaleCL 0) z|≤B*ε:=by
  intro K W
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

  let V:=K ⁻¹' (Ioo (-rc) rc×ˢ((univ:Set ℝ)×ˢMetric.ball b ac))
  let Z:=K ⁻¹' (Icc (-rc) rc×ˢ(Icc (0:ℝ) 0×ˢMetric.closedBall b ac))
  have vo:IsOpen V:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage K.continuous
  have vs:V⊆S:=fun z h=>⟨⟨h.1.1.le,h.1.2.le⟩,mem_univ _,Metric.ball_subset_closedBall h.2.2⟩
  have zs:Z⊆S:=fun z h=>⟨h.1,mem_univ _,h.2.2⟩
  have zc:IsCompact Z:=by
    have eq:Z=J '' (Icc (-rc) rc×ˢ(Icc (0:ℝ) 0×ˢMetric.closedBall b ac)):=by
      ext z;constructor
      · intro h;exact ⟨K z,h,jk z⟩
      · rintro ⟨v,h,rfl⟩;change K (J v)∈(Icc (-rc) rc×ˢ(Icc (0:ℝ) 0×ˢMetric.closedBall b ac));rwa [kj]
    rw [eq];exact (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall b ac))).image Jc
  have zv:Convex ℝ Z:=((convex_Icc (-rc) rc).prod ((convex_Icc (0:ℝ) 0).prod (convex_closedBall b ac))).linear_preimage K.toLinearMap
  have mulrad(e:ℝ)(he:e∈Icc (0:ℝ) 1)(v:ℝ)(hv:v∈Ioo (-rc) rc):e*v∈Icc (-rc) rc:=by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg he.1]
    exact (mul_le_of_le_one_left (abs_nonneg v) he.2).trans (abs_le.mpr ⟨hv.1.le,hv.2.le⟩)
  have onto(e)(he:e∈Ioo (0:ℝ) 1):MapsTo (actualNHDilation e) V S:=by
    intro x hx
    obtain ⟨_t,rr,aa,bb⟩:=actualNH_same_native_dilation_axis_reads e x
    change (axisRead 1 (actualNHDilation e x)∈Icc (-rc) rc) ∧ (_∈(univ:Set ℝ)) ∧ (axisRead 2 (actualNHDilation e x),axisRead 3 (actualNHDilation e x))∈Metric.closedBall b ac
    rw [rr,aa,bb]
    exact ⟨mulrad e ⟨he.1.le,he.2.le⟩ _ hx.1,mem_univ _,Metric.ball_subset_closedBall hx.2.2⟩
  have ref(e)(he:e∈Icc (0:ℝ) 1):MapsTo (actualNHReferenceRadialScaleCL e) V Z:=by
    intro x hx
    have ks:K (actualNHReferenceRadialScaleCL e x)=(e*(K x).1,0,(K x).2.2):=by
      ext <;> simp [K,actualSingleNullCollarRead,actualNHReferenceRadialScaleCL,axisRead,eAxis,smul_eq_mul] <;> ring
    change K (actualNHReferenceRadialScaleCL e x)∈(Icc (-rc) rc×ˢ(Icc (0:ℝ) 0×ˢMetric.closedBall b ac));rw [ks]
    exact ⟨mulrad _ he _ hx.1,⟨le_rfl,le_rfl⟩,Metric.ball_subset_closedBall hx.2.2⟩
  refine ⟨rc,half_pos dp,ac,half_pos ep,angles,?_,?_⟩
  · intro f fc per
    let cap:={x∈S|axisRead 0 x∈Icc (0:ℝ) P}
    have cc:ContinuousOn (fun x=>|f x|) cap:=fc.abs.mono (fun _ hx=>inc hx.1)
    obtain ⟨B,bd⟩:=(compact.image_of_continuousOn cc).bddAbove
    refine ⟨B,?_⟩
    intro z hz
    obtain ⟨v,hv,ht,_,val⟩:=gnc_actual_same_period_fundamental_representative S f P pp ST (fun x hx=>per x (inc hx)) z (vs hz)
    rw [←val];exact bd ⟨v,⟨hv,ht⟩,rfl⟩
  · intro f fs per flat I
    exact actualNH_the_original_periodic_coefficient_pays_linear_convergence_of_every_true_dilated_word f W S V Z wo vo inc (zs.trans inc) zc zv ST WT P pp compact seg fs per flat onto ref rc (half_pos dp).le (fun _ h=>abs_le.mpr ⟨h.1.1.le,h.1.2.le⟩) I
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_signed_material_Gaussian_end_itself_has_one_smaller_angular_disk_with_uniform_periodic_bounds_and_linear_near_horizon_convergence_of_every_native_word_at_all_real_times
