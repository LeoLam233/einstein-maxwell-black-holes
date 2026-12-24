import C30RSeatEndsEachOfTheTwoActualMixedOriginalRindlerEndsAndAnyOfItsAlreadySelectedPhysicalCapScreensPayBothTrueInstalledPowerBarriersAndTheFullFirstJetOfTheVerySameSwitchR2
import C30RTod5TheActualInnerAndOuterSwitchRadiiAreExactlyUnroundedOnBothPagesWithTheirTrueSignedRadialDerivativeR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ×ℝ

def originalClosedPowerAxisPoint (v:ℝ):E:=v • eAxis 1
def originalClosedPowerAxisWindow : Set E:=originalClosedPowerAxisPoint '' Icc (1/2:ℝ) 1

theorem the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates :
 IsCompact originalClosedPowerAxisWindow ∧
 (∀w∈originalClosedPowerAxisWindow,w 0=0 ∧ w 1∈Icc (1/2:ℝ) 1 ∧ (w 2,w 3)=(0:Ω)) ∧
 ∀v:ℝ,originalClosedPowerAxisPoint v 0=0 ∧ originalClosedPowerAxisPoint v 1=v ∧ (originalClosedPowerAxisPoint v 2,originalClosedPowerAxisPoint v 3)=(0:Ω):=by
 have cont:Continuous originalClosedPowerAxisPoint:=continuous_id.smul continuous_const
 have id(v:ℝ):originalClosedPowerAxisPoint v 0=0 ∧ originalClosedPowerAxisPoint v 1=v ∧ (originalClosedPowerAxisPoint v 2,originalClosedPowerAxisPoint v 3)=(0:Ω):=by
   simp [originalClosedPowerAxisPoint,eAxis]
 refine ⟨isCompact_Icc.image cont,?_,id⟩
 rintro w ⟨v,hv,rfl⟩
 exact ⟨(id v).1,(id v).2.1.symm ▸ hv,(id v).2.2⟩

/-- For an arbitrary actual signed shell coordinate, both closed edges are included.
The original sign of the page and its radius recover exactly the old signed coordinate;
time translation is carried by the origin of the time coordinate, not by a bounded-preimage
hypothesis on the physical time. -/
theorem a_point_of_the_installed_two_sided_closed_inner_band_has_its_exact_scaled_ratio_in_the_single_compact_test_window_and_recovers_its_literal_signed_radius
 (ε g ξ:ℝ)(ep:0<ε)(gp:0<g)(lo:g*(ε/4)≤|ξ|)(hi:|ξ|≤g*(3*ε/4)):
 let r:=c30rTod5NativeSignedAffineRadius false ε g ξ
 let σ:ℝ:=if ξ<0 then -1 else 1
 let z:=originalClosedPowerAxisPoint (r/ε)
 z∈originalClosedPowerAxisWindow ∧ |σ|=1 ∧ z 0=0 ∧ ε*(z 1)=r ∧ (z 2,z 3)=(0:Ω) ∧
 σ*g*ε*((z 1)-1/4)=ξ ∧ r∈Icc (ε/2) ε ∧ 0<r:=by
 intro r σ z
 obtain ⟨low,high,_⟩:=c30rTod5_the_true_physical_switch_on_either_page_reads_the_unrounded_native_radius_and_its_actual_signed_derivative false ε g ξ ep gp lo hi
 change ε/2≤r at low
 change r≤ε at high
 have rz:r/ε∈Icc (1/2:ℝ) 1:=⟨(le_div_iff₀ ep).mpr (by linarith), (div_le_iff₀ ep).mpr (by linarith)⟩
 have zz:=the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.2 (r/ε)
 have sx:σ*|ξ|=ξ:=by
   by_cases h:ξ<0
   · simp [σ,if_pos h,abs_of_neg h]
   · simp [σ,if_neg h,abs_of_nonneg (le_of_not_gt h)]
 have s0:|σ|=1:=by dsimp [σ];split <;> norm_num
 have rs:ε*(z 1)=r:=by change ε*(originalClosedPowerAxisPoint (r/ε) 1)=r;rw [zz.2.1];field_simp
 have direct:g*(r-ε/4)=|ξ|:=by change g*(ε/4+|ξ|/g-ε/4)=|ξ|;field_simp;ring
 refine ⟨⟨r/ε,rz,rfl⟩,s0,zz.1,rs,zz.2.2,?_,⟨low,high⟩,(half_pos ep).trans_le low⟩
 calc σ*g*ε*((z 1)-1/4)=σ*(g*(ε*(z 1)-ε/4)):=by ring
      _=ξ:=by rw [rs,direct,sx]

/-- Compact angular feet and the actual compact set of radial ratios give
one positive width for the *same* open four-dimensional Gaussian/Rindler room.
The signed unequal ordinary ratios and the two mixed unit ratios are both allowed. -/
theorem the_actual_compact_angular_foot_stays_in_its_own_genuine_signed_normal_room_for_all_small_closed_switch_radii
    (O:Set E)(op:IsOpen O)(K:Set Ω)(kc:IsCompact K)(foot:∀y∈K,c30rTod5LiftArmScreen y∈O)
    (μ ν κ η l:ℝ)(ηp:0<η)(kp:0<κ):
 ∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀y∈K,∀z∈originalClosedPowerAxisWindow,
  let r:=ε*(axisRead 1 z)
  c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z∈O ∧
  r∈Ioo (0:ℝ) η ∧ (κ/2)*r^2<η ∧ l < -Real.log r ∧
  (r*Real.exp (κ*axisRead 0 z),r*Real.exp (-(κ*axisRead 0 z)))∈truePositiveNormalSquare η:=by
 classical
 let lin:ℝ×(Ω×E)→E:=fun z=>c30rTod5LiftArmScreen z.2.1+z.1 • actualTwoRatioRindlerShape μ ν κ z.2.2
 have sc:Continuous c30rTod5LiftArmScreen:= (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
 have f:Continuous lin:=(sc.comp (continuous_fst.comp continuous_snd)).add (continuous_fst.smul (((both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.continuous).comp (continuous_snd.comp continuous_snd)))
 have start:({(0:ℝ)} :Set ℝ)×ˢ(K×ˢoriginalClosedPowerAxisWindow)⊆lin ⁻¹' O:=by
   rintro ⟨v,y,z⟩ ⟨h,hy,_⟩
   obtain rfl:v=0:=h
   simpa only [mem_preimage,lin,zero_smul,add_zero] using foot y hy
 obtain ⟨U,V,uo,_,zero,whole,all⟩:=generalized_tube_lemma isCompact_singleton
   (kc.prod the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.1) (op.preimage f) start
 obtain ⟨e,ep,inside⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (zero (mem_singleton 0)))
 let a:=Real.sqrt (2*η/κ)
 have ap:0<a:=Real.sqrt_pos.2 (by positivity)
 have a2:a^2=2*η/κ:=Real.sq_sqrt (by positivity)
 refine ⟨min (min e η) (min a (Real.exp (-l))),lt_min (lt_min ep ηp) (lt_min ap (Real.exp_pos _)),?_⟩
 rintro ε ⟨εp,εs⟩ y hy z hz r
 have cap:=the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.1 z hz
 have eε:ε<e:=εs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
 have eη:ε<η:=εs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
 have ea:ε<a:=εs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
 have el:ε<Real.exp (-l):=εs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
 have rp:0<r:=mul_pos εp (lt_of_lt_of_le (by norm_num:0<(1/2:ℝ)) cap.2.1.1)
 have ru:r≤ε:=by
   change ε*(z 1)≤ε
   simpa only [mul_one] using (mul_le_mul_of_nonneg_left cap.2.1.2 εp.le)
 have small:(κ/2)*r^2<η:=by
   have ra:r<a:=ru.trans_lt ea
   have q:r^2<a^2:=sq_lt_sq' (by linarith) ra
   rw [a2] at q
   have mul: r^2*κ<2*η:=(lt_div_iff₀ kp).mp q
   nlinarith only [mul]
 have depth:l < -Real.log r:=by
   have h:Real.log r<Real.log (Real.exp (-l)):=(Real.log_lt_log_iff rp (Real.exp_pos _)).2 (ru.trans_lt el)
   rw [Real.log_exp] at h;linarith
 have go:ε∈U:=inside (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos εp] using eε)
 have use:lin (ε,y,z)∈O:=all ⟨go,whole ⟨hy,hz⟩⟩
 have rη:=ru.trans_lt eη
 have zt:axisRead 0 z=0:=cap.1
 refine ⟨use,⟨rp,rη⟩,small,depth,?_⟩
 simpa only [zt,mul_zero,neg_zero,Real.exp_zero,mul_one,truePositiveNormalSquare,mem_prod,mem_Ioo] using (show (0<r ∧ r<η) ∧(0<r ∧ r<η) from ⟨⟨rp,rη⟩,⟨rp,rη⟩⟩)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_point_of_the_installed_two_sided_closed_inner_band_has_its_exact_scaled_ratio_in_the_single_compact_test_window_and_recovers_its_literal_signed_radius
#print axioms EMClassification.C30RSeatEnds.the_actual_compact_angular_foot_stays_in_its_own_genuine_signed_normal_room_for_all_small_closed_switch_radii
