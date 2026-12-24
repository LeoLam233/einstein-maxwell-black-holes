import C30RSeatEndsTheSameOrdinaryAndBothMixedPositivePhysicalRimsPayTheirTrueUnchangedOldPowerPricesOverOneFiniteNativeDomainCoverOfEveryDeepAngleBeforeTheCutR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)

def OriginalPositiveRetainedPowerReadAt (metric:E→Mat)(b p r m:ℝ)(z:E):Prop:=
 let slope:=fun (u:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5ActualNondegenerateScaledPowerSlope b p u (w 1) else 0
 let a:=r^p
 (metric z).det<0 ∧ 0<stationaryGraphPressure metric (slope a) z ∧ 0<stationaryGraphPressure metric (slope (-a)) z ∧
 chartVectorDivergence metric (stationaryGraphNormalCoord metric (slope a)) z≤ -(m*a) ∧
 m*a≤chartVectorDivergence metric (stationaryGraphNormalCoord metric (slope (-a))) z

theorem the_actual_untouched_original_positive_end_at_every_deep_orbit_owns_a_physical_receiver_for_the_same_true_radius_two_sided_graph_prices_and_native_open_normal_domain
 {Q C:Type*}[TopologicalSpace Q][TopologicalSpace C]
 (e:OpenPartialHomeomorph Q (ℝ×C))(a:C→OpenPartialHomeomorph C Ω)(other:C→Set C)(room:C→Set Ω)
 (U:C→Set E)(μ ν κ η l b p:ℝ)(G:C→ℝ→ℝ→Ω→E→Mat)(jet:C→Set Ω→ℝ→ℝ→Prop)
 (uniform:ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains a
    other room U μ ν κ η l
    (fun k K=>OriginalUntouchedPhysicalRetainedPositivePowerAt (G k) K b p originalClosedPowerAxisWindow) jet):
 ∃(F:Finset C)(δ cmin:ℝ),0<δ ∧ 0<cmin ∧ ∀q∈e.source,
 let r:=Real.exp (-(e q).1)
 (r < δ) → ∃i∈F,let y:=(e q).2;let v:=a i y;let z:=originalClosedPowerAxisPoint 1
 y∈(a i).source ∧ v∈room i ∧
 c30rTod5LiftArmScreen v+r • actualTwoRatioRindlerShape μ ν κ z∈U i ∧
 r∈Ioo (0:ℝ) η ∧ (κ/2)*r^2<η ∧ l<(e q).1 ∧
 ∀s∈Icc (0:ℝ) 1,OriginalPositiveRetainedPowerReadAt (G i s r v) b p r cmin z:=by
 classical
 obtain ⟨F,K,δ,cmin,B,dp,cp,_,cover,bounds⟩:=uniform
 refine ⟨F,δ,cmin,dp,cp,?_⟩
 intro q qe r small
 obtain ⟨i,hi,belongs⟩:=cover ((e q).2)
 obtain ⟨_,src,_,near,admits,rp,m,_,_,width,mm,_,_,pow,_⟩:=bounds i hi
 refine ⟨i,hi,?_⟩
 intro y v z
 have rz:0<r:=Real.exp_pos _
 have one:z∈originalClosedPowerAxisWindow:=⟨1,by constructor <;>norm_num,rfl⟩
 have axis:axisRead 1 z=1:=(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.2 1).2.1
 have vk:v∈(a i) '' K i:=⟨y,belongs,rfl⟩
 have native:=admits r ⟨rz,small⟩ v vk z one
 change _ ∧ r*axisRead 1 z∈_ ∧ κ/2*(r*axisRead 1 z)^2<η ∧ l < -Real.log (r*axisRead 1 z) ∧ _ at native
 rw [axis,mul_one] at native
 have dep:l<(e q).1:=by simpa only [r,Real.log_exp,neg_neg] using native.2.2.2.1
 refine ⟨(src belongs).1,near vk,native.1,native.2.1,native.2.2.1,dep,?_⟩
 intro s hs
 obtain ⟨det,pp,pm,upper,lower⟩:=pow s hs v vk r ⟨rz,small.trans_le width⟩ z one
 have cmp:cmin*r^p≤m*r^p:=mul_le_mul_of_nonneg_right mm (Real.rpow_nonneg rz.le p)
 exact ⟨det,pp,pm,(show _≤ -(m*r^p) by simpa only [neg_mul] using upper).trans (neg_le_neg cmp),cmp.trans lower⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_untouched_original_positive_end_at_every_deep_orbit_owns_a_physical_receiver_for_the_same_true_radius_two_sided_graph_prices_and_native_open_normal_domain
