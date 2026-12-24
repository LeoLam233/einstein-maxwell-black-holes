import TOD6_OTHER_END_ACTUAL_THE_FIRST_TIME_COLUMN_OF_THE_REAL_ORIGINAL_TIME_AND_ANGLE_HORIZON_SHEET_IS_THE_INTRINSIC_UNRESCALED_VELOCITY_OF_ITS_NATIVE_FIXED_ANGLE_CURVE
import TOD6_OTHER_END_ACTUAL_ANY_REAL_SMOOTH_ORDINARY_HORIZON_ROOM_WITH_NULL_CLOCK_LINES_INHERITS_A_TRANSVERSE_METRIC_INDEPENDENT_OF_ALL_GENERATOR_TIMES_WITHOUT_IDENTIFYING_ITS_CLOCK_WITH_A_SPECIAL_AFFINE_GRADIENT_R4
import TOD6_OTHER_END_ACTUAL_THE_BARE_ORDINARY_PHYSICAL_HORIZON_POSSESSES_ONE_NATIVE_SCREEN_ROOM_WITH_FIXED_OPEN_ALL_ORDERS_SMOOTHNESS_TRUE_METRIC_ROWS_AND_THE_EXACT_SAME_GENERATOR_EQUIVALENCE_R6
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def OriginalNormalizedSmoothNullLeafRoom.actualTimeAngleSweep {H:ClassificationInput (M:=M) (S:=S)} {p:M}
    (A:OriginalNormalizedSmoothNullLeafRoom H p) (w:ℝ×(ℝ×ℝ)) : M:=A.toPhysical (w.1,(w.2,0))
def OriginalNormalizedSmoothNullLeafRoom.actualNativeAngleMetric {H:ClassificationInput (M:=M) (S:=S)} {p:M}
    (A:OriginalNormalizedSmoothNullLeafRoom H p) (y u v:ℝ×ℝ):ℝ:=
    let df:=mfderiv 𝓘(ℝ,ℝ×(ℝ×ℝ)) STModel A.actualTimeAngleSweep (0,y)
    H.g (A.actualTimeAngleSweep (0,y)) (df (0,u)) (df (0,v))

theorem OriginalNormalizedSmoothNullLeafRoom.the_sweep_of_this_specific_normalized_ordinary_room_reads_its_same_physical_angular_metric_at_every_nearby_clock_and_annihilates_arbitrary_clock_components_in_both_slots
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (A:OriginalNormalizedSmoothNullLeafRoom H p) (ord:p∈H.Hplus):
    ∀ᶠ x:ℝ×(ℝ×ℝ) in 𝓝 0,
      ContMDiffAt 𝓘(ℝ,ℝ×(ℝ×ℝ)) STModel ∞ A.actualTimeAngleSweep x ∧
      ∀u v:ℝ×(ℝ×ℝ),let D:=mfderiv 𝓘(ℝ,ℝ×(ℝ×ℝ)) STModel A.actualTimeAngleSweep x
        H.g (A.actualTimeAngleSweep x) (D u) (D v)=A.actualNativeAngleMetric x.2 u.2 v.2:=by
  let E:=ℝ×(ℝ×ℝ)
  let I:=𝓘(ℝ,E)
  let Z:=fun x:E=>(x.1,(x.2,(0:ℝ)))
  let J:=A.actualTimeAngleSweep
  have Z0:Z 0=0:=rfl
  have zreg:ContDiff ℝ ∞ Z:=by
    change ContDiff ℝ ∞ (fun x:ℝ×(ℝ×ℝ)=>(x.1,(x.2,(0:ℝ))))
    exact contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have zt:Tendsto Z (𝓝 0) (𝓝 0):=Z0 ▸ zreg.continuous.continuousAt.tendsto
  have reg:∀ᶠ x:E in 𝓝 0,ContMDiffAt I STModel ∞ J x:=by
    filter_upwards [zt.eventually A.smooth_to] with x h
    exact h.comp x (contMDiffAt_iff_contDiffAt.mpr zreg.contDiffAt)
  have face:∀ᶠ x:E in 𝓝 0,J x∈H.HplusClosed ∧ let D:=mfderiv I STModel J x
      H.g (J x) (D (1,0)) (D (1,0))=0:=by
    filter_upwards [zt.eventually A.native_face,reg] with x h hs
    obtain ⟨_,_,hn⟩:=h.2.2 rfl
    have e:=the_native_first_clock_column_of_an_original_time_and_angle_parametrized_null_sheet_is_its_genuine_fixed_angle_spacetime_velocity J x.1 x.2 (hs.mdifferentiableAt (by simp))
    refine ⟨h.2.1.mpr rfl,?_⟩
    change H.g (J (x.1,x.2)) (mfderiv 𝓘(ℝ,ℝ×(ℝ×ℝ)) STModel J (x.1,x.2) (1,0)) (mfderiv 𝓘(ℝ,ℝ×(ℝ×ℝ)) STModel J (x.1,x.2) (1,0))=0
    rw [←e];exact hn
  have jo:J 0∈H.Hplus:=by change A.toPhysical 0∈H.Hplus;rw [A.to_zero];exact ord
  obtain ⟨r,hr,price⟩:=H.every_actual_spacetime_parametrization_of_the_ordinary_horizon_by_null_clock_curves_has_a_full_open_box_on_which_its_physical_metric_descends_to_the_two_angles_independently_of_the_native_clock J jo (reg.mono fun _ h=>h.of_le (by simp)) face
  have tnear:∀ᶠ x:E in 𝓝 0,x.1∈Ioo (-r) r:=continuous_fst.continuousAt.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)
  have bnear:∀ᶠ x:E in 𝓝 0,x.2∈ball (0:ℝ×ℝ) r:=continuous_snd.continuousAt.eventually (ball_mem_nhds _ hr)
  filter_upwards [reg,tnear,bnear] with x h ht hb
  refine ⟨h,?_⟩
  let D:E→L[ℝ]TVec (J x):=mfderiv I STModel J x
  let G:=H.g (J x)
  obtain ⟨rad,clock⟩:=price x.2 hb x.1 ht
  have rrow(w:E):G (D (1,0)) (D w)=0:=rad w
  have crow(w:E):G (D w) (D (1,0))=0:=by
    obtain ⟨F,form⟩:=H.lorentz (J x)
    have sy:G (D w) (D (1,0))=G (D (1,0)) (D w):=by dsimp [G];rw [form (D w) (D (1,0)),form (D (1,0)) (D w)];simp only [mul_comm]
    exact sy.trans (rrow w)
  have split(w:E):D w=w.1 • D (1,0)+D (0,w.2):=by
    have e:w=w.1 • ((1:ℝ),(0:ℝ×ℝ))+(0,w.2):=by
      apply Prod.ext
      · change w.1=w.1*1+0;ring
      · change w.2=w.1 • (0:ℝ×ℝ)+w.2;rw [smul_zero,zero_add]
    calc D w=D (w.1 • ((1:ℝ),(0:ℝ×ℝ))+(0,w.2)):=congrArg D e
         _=_:=by rw [D.map_add,D.map_smul]
  intro u v
  change G (D u) (D v)=A.actualNativeAngleMetric x.2 u.2 v.2
  calc
   _=G (D (0,u.2)) (D v):=by
      conv_lhs => rw [split u]
      simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,rrow,mul_zero,zero_add]
   _=G (D (0,u.2)) (D (0,v.2)):=by
      conv_lhs => rw [split v]
      simp only [map_add,map_smul,smul_eq_mul,crow,mul_zero,zero_add]
   _=A.actualNativeAngleMetric x.2 u.2 v.2:=clock (0,u.2) (0,v.2)
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_sweep_of_this_specific_normalized_ordinary_room_reads_its_same_physical_angular_metric_at_every_nearby_clock_and_annihilates_arbitrary_clock_components_in_both_slots
