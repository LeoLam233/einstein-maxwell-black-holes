import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SPHERE_NONPOLE_APPROACH_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_OBSERVABLES

/-! The native open product really contains a dense nonpolar subset,
without excluding the root or moving it to another radial carrier. -/
namespace EMClassification.KNConverse
open Set Function Filter TopologicalSpace
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

theorem kn_actual_native_nonpolar_is_dense_at_every_true_radius (U:Opens ℝ) :
    Dense {x:KNTrueOpenProduct U | |x.2.2.val 2|<1} := by
  let X:=KNTrueOpenProduct U
  let D:Set X:={x:KNTrueOpenProduct U | |x.2.2.val 2|<1}
  intro x
  change x∈closure D
  by_cases N:|x.2.2.val 2|<1
  · exact subset_closure N
  have h : |x.2.2.val 2|=1 :=
    le_antisymm (kn_actual_native_direction_axial_height_abs_le_one x.2.2) (le_of_not_gt N)
  let f:=knActualNativeFillPoleCurve x.2.2 h
  obtain ⟨fc,fz,fN⟩:=kn_actual_native_fill_pole_curve_reads_original_base_continuously x.2.2 h
  let a:ℝ→X:=fun t=>(x.1,x.2.1,f t)
  have ac : Continuous a:=continuous_const.prodMk (continuous_const.prodMk fc)
  have a0 : a 0=x:=Prod.ext rfl (Prod.ext rfl fz)
  have p0 : (0:ℝ)∈closure (Ioo (0:ℝ) Real.pi) := by
    rw [closure_Ioo (show (0:ℝ)≠Real.pi from ne_of_lt Real.pi_pos)]
    exact ⟨le_rfl,Real.pi_pos.le⟩
  let l:=𝓝[Ioo (0:ℝ) Real.pi] (0:ℝ)
  let _ : NeBot l:=mem_closure_iff_nhdsWithin_neBot.mp p0
  have hA : Tendsto a l (𝓝 x) := a0 ▸ ac.continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto hA
  exact Filter.mem_of_superset self_mem_nhdsWithin (fun t T=>fN t T)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_nonpolar_is_dense_at_every_true_radius
