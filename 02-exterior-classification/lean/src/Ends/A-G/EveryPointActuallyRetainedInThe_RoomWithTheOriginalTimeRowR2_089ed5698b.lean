import C30RSeatEndsEveryActualClosedInnerSwitchPointHasItsGenuineSignedPageRatioInOneFixedCompactTimeZeroWindowAndShrinksIntoTheOriginalPhysicalNormalRoomR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ×ℝ

/-- On the retained material the scaling parameter is the radius of the point,
not the truncation scale.  The signed old chart can be any open old room. -/
theorem the_very_same_retained_original_orbit_point_and_its_real_stationary_clock_own_an_open_power_ratio_germ_preserving_the_actual_material_branch_and_scaled_radial_price
 {Q C:Type*}[TopologicalSpace Q][TopologicalSpace C]
 (e:OpenPartialHomeomorph Q (ℝ×C))(q:Q)(qe:q∈e.source)(l:ℝ)(late:l<(e q).1)
 (P:StationaryFlow C)(pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))
 (a:OpenPartialHomeomorph C Ω)(src:(e q).2∈a.source)
 (O:Set Q)(oo:IsOpen O)(qo:q∈O)(T σ:ℝ):
 let r:=Real.exp (-(e q).1)
 let y:=(e q).2
 let c:=a y
 let z₀:=originalClosedPowerAxisPoint 1
 let rad:=fun z:E=>r*axisRead 1 z
 let moving:=fun z:E=>c+r • (axisRead 2 z,axisRead 3 z)
 let label:=fun z:E=>P.eval (-(axisRead 0 z)) (a.symm (moving z))
 let cored:=fun z:E=>(-Real.log (rad z),label z)
 let orbit:=fun z:E=>e.symm (cored z)
 let clock:=fun z:E=>T+σ*axisRead 0 z
 0<r ∧ z₀∈originalClosedPowerAxisWindow ∧ rad z₀=r ∧ cored z₀=e q ∧ orbit z₀=q ∧ clock z₀=T ∧
 (∀ᶠ z in 𝓝 z₀,0<rad z ∧ l < -Real.log (rad z) ∧ moving z∈a.target ∧ cored z∈e.target ∧
   orbit z∈O ∧ orbit z∈e.source ∧ e (orbit z)=cored z) ∧
 (∀z:E,HasFDerivAt clock (σ • axisRead 0) z) ∧
 (∀z:E,HasFDerivAt rad (r • axisRead 1) z):=by
 intro r y c z₀ rad moving label cored orbit clock
 have rp:0<r:=Real.exp_pos _
 have central:=the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.2 1
 have zt:axisRead 0 z₀=0:=central.1
 have zr:axisRead 1 z₀=1:=central.2.1
 have za:(axisRead 2 z₀,axisRead 3 z₀)=(0:Ω):=central.2.2
 have radius:rad z₀=r:=by dsimp only [rad];rw [zr,mul_one]
 have yy:moving z₀=c:=by dsimp only [moving];rw [za,smul_zero,add_zero]
 have ly:label z₀=y:=by dsimp only [label];rw [yy,zt,neg_zero,P.zero,a.left_inv src]
 have logeq:-Real.log r=(e q).1:=by change -Real.log (Real.exp (-(e q).1))=_;rw [Real.log_exp,neg_neg]
 have eq:cored z₀=e q:=by dsimp only [cored];rw [radius,logeq,ly]
 have qeq:orbit z₀=q:=by dsimp only [orbit];rw [eq,e.left_inv qe]
 have ofrac:Continuous rad:=continuous_const.mul (axisRead 1).continuous
 have proj:Continuous (fun z:E=>(axisRead 2 z,axisRead 3 z)) := (axisRead 2).continuous.prodMk (axisRead 3).continuous
 have cm:Continuous moving:=continuous_const.add (proj.const_smul r)
 have target:(moving z₀)∈a.target:=yy.symm ▸ a.map_source src
 have ac:ContinuousAt (fun z:E=>a.symm (moving z)) z₀:=(a.symm.continuousOn.continuousAt (a.open_target.mem_nhds target)).comp cm.continuousAt
 have lc:ContinuousAt label z₀:=pc.continuousAt.comp (((axisRead 0).continuous.neg.continuousAt).prodMk ac)
 have rc:ContinuousAt (fun z:E=>-Real.log (rad z)) z₀:=(Real.continuousAt_log (by rw [radius];exact rp.ne')).comp ofrac.continuousAt |>.neg
 have ccore:ContinuousAt cored z₀:=rc.prodMk lc
 have ht:cored z₀∈e.target:=eq.symm ▸ e.map_source qe
 have oq:ContinuousAt orbit z₀:=(e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ht)).comp ccore
 have xt:clock z₀=T:=by dsimp only [clock];rw [zt,mul_zero,add_zero]
 have start:z₀∈originalClosedPowerAxisWindow:=⟨1,by constructor <;> norm_num,rfl⟩
 refine ⟨rp,start,radius,eq,qeq,xt,?_,?_,?_⟩
 · have h₁:∀ᶠ z in 𝓝 z₀,0<rad z:=ofrac.continuousAt.eventually (isOpen_Ioi.mem_nhds (show 0<rad z₀ by rwa [radius]))
   have h₂:∀ᶠ z in 𝓝 z₀,l < -Real.log (rad z):=rc.eventually (isOpen_Ioi.mem_nhds (show l < -Real.log (rad z₀) by rwa [radius,logeq]))
   have h₃:=cm.continuousAt.eventually (a.open_target.mem_nhds target)
   have h₄:=ccore.eventually (e.open_target.mem_nhds ht)
   have h₅:=oq.eventually (oo.mem_nhds (qeq.symm ▸ qo))
   filter_upwards [h₁,h₂,h₃,h₄,h₅] with z z1 z2 z3 z4 z5
   exact ⟨z1,z2,z3,z4,z5,e.map_target z4,e.right_inv z4⟩
 · intro z
   have dre:HasFDerivAt (fun x:E=>σ*(axisRead 0 x)) (σ • axisRead 0) z:=(axisRead 0).hasFDerivAt.const_smul σ
   exact dre.const_add T
 · intro z;exact (axisRead 1).hasFDerivAt.const_smul r
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_very_same_retained_original_orbit_point_and_its_real_stationary_clock_own_an_open_power_ratio_germ_preserving_the_actual_material_branch_and_scaled_radial_price
