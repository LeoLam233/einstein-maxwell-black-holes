import TOD2_REALIZATION_KN_ACTUAL_NATIVE_Q_SPHERE_ALL_NONPOLES_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_DETECTOR

/-! An original physical point with n₂ strictly between the poles
is reached by the genuine fixed-orientation Cartesian product
map with q=-n₂. The domain is the actual open written room. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

def knActualNativeQRoom (U:Opens ℝ) : Opens E :=
  ⟨{z:E|axisRead 1 z∈U∧axisRead 2 z∈Ioo (-1:ℝ) 1},
    (U.isOpen.preimage (axisRead 1).continuous).inter (isOpen_Ioo.preimage (axisRead 2).continuous)⟩

def knActualNativeQProductMap (U:Opens ℝ) (z:knActualNativeQRoom U) : KNTrueOpenProduct U :=
  (axisRead 0 z.val,⟨axisRead 1 z.val,z.property.1⟩,
    ⟨knActualPositiveLatSphere (axisRead 2 z.val) (axisRead 3 z.val),
      (kn_original_positive_latitude_radius_and_unit (axisRead 2 z.val) (axisRead 3 z.val) z.property.2).2.2⟩)

theorem kn_actual_native_Q_reaches_every_original_nonpolar_stationary_point
    (U:Opens ℝ) (p:KNTrueOpenProduct U) (P:|p.2.2.val 2|<1) :
    ∃ z:knActualNativeQRoom U,knActualNativeQProductMap U z=p := by
  obtain ⟨q,ψ,Q,_,N⟩:=kn_actual_native_oriented_latitude_map_covers_every_nonpole p.2.2 P
  let ξ:=p.1 • eAxis 0+p.2.1.val • eAxis 1+q • eAxis 2+ψ • eAxis 3
  have T : axisRead 0 ξ=p.1 := by simp [ξ,eAxis,axisRead]
  have R : axisRead 1 ξ=p.2.1.val := by simp [ξ,eAxis,axisRead]
  have C : axisRead 2 ξ=q := by simp [ξ,eAxis,axisRead]
  have A : axisRead 3 ξ=ψ := by simp [ξ,eAxis,axisRead]
  have X : ξ∈knActualNativeQRoom U:=by
    change axisRead 1 ξ∈U∧axisRead 2 ξ∈Ioo (-1:ℝ) 1
    rw [R,C]
    exact ⟨p.2.1.property,Q⟩
  refine ⟨⟨ξ,X⟩,Prod.ext T (Prod.ext (Subtype.ext R) (Subtype.ext ?_))⟩
  change knActualPositiveLatSphere (axisRead 2 ξ) (axisRead 3 ξ)=p.2.2.val
  rwa [C,A]

theorem kn_actual_native_Q_product_is_continuous_from_true_coordinates (U:Opens ℝ) :
    Continuous (knActualNativeQProductMap U) := by
  let D:=knActualNativeQRoom U
  have P (i:Ix4) : Continuous (fun z:D=>axisRead i z.val) :=
    (axisRead i).continuous.comp continuous_subtype_val
  have R : Continuous (fun z:D=>(⟨axisRead 1 z.val,z.property.1⟩:U)) :=
    (P 1).subtype_mk _
  have C : Continuous (fun z:D=>knActualPositiveLatRadius (axisRead 2 z.val)) := by
    unfold knActualPositiveLatRadius
    exact Real.continuous_sqrt.comp (continuous_const.sub ((P 2).pow 2))
  have Q : Continuous (fun z:D=>
      (⟨knActualPositiveLatSphere (axisRead 2 z.val) (axisRead 3 z.val),
        (kn_original_positive_latitude_radius_and_unit (axisRead 2 z.val) (axisRead 3 z.val) z.property.2).2.2⟩:
          KNUnitDirection)) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact C.mul (Real.continuous_cos.comp (P 3))
    · exact C.mul (Real.continuous_sin.comp (P 3))
    · exact (P 2).neg
  exact (P 0).prodMk (R.prodMk Q)

theorem kn_actual_Q_into_true_native_atlas_is_smooth (U:Opens ℝ) :
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U) := knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U) := actualLinearReceivingChartedSpace knProductToPublishedModel
    ContMDiff STModel STModel ∞ (knActualNativeQProductMap U) := by
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U) := knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U) := actualLinearReceivingChartedSpace knProductToPublishedModel
  apply kn_actual_smooth_into_open_product_from_same_five_observations STModel U
    (knActualNativeQProductMap U) (kn_actual_native_Q_product_is_continuous_from_true_coordinates U)
  let D:=knActualNativeQRoom U
  let p:=fun (i:Ix4) (z:D)=>axisRead i z.val
  have M (i:Ix4) : ContMDiff STModel RModel ∞ (p i) :=
    (axisRead i).contDiff.contMDiff.comp (contMDiff_subtype_val (I:=STModel) (U:=D))
  have C : ContMDiff STModel RModel ∞ (fun z:D=>knActualPositiveLatRadius (p 2 z)) := by
    intro z
    have h : 0<1-(p 2 z)^2 := by
      have r0 := (kn_original_positive_latitude_radius_and_unit (p 2 z) (p 3 z) z.property.2).1
      have H : (knActualPositiveLatRadius (p 2 z))^2=1-(p 2 z)^2 :=
        (kn_original_positive_latitude_radius_and_unit (p 2 z) (p 3 z) z.property.2).2.1
      rw [←H]
      positivity
    have A : ContMDiffAt STModel RModel ∞ (fun z:D=>1-(p 2 z)^2) z :=
      by simpa [pow_two] using
        ((show ContMDiff STModel RModel ∞ (fun _:D=>(1:ℝ)) from contMDiff_const).sub
          ((M 2).smul (M 2))).contMDiffAt (x:=z)
    exact (Real.contDiffAt_sqrt h.ne').contMDiffAt.comp z A
  have S : ContMDiff STModel RModel ∞ (fun z:D=>Real.sin (p 3 z)) :=
    (show ContMDiff RModel RModel ∞ Real.sin from Real.contDiff_sin.contMDiff).comp (M 3)
  have T : ContMDiff STModel RModel ∞ (fun z:D=>Real.cos (p 3 z)) :=
    (show ContMDiff RModel RModel ∞ Real.cos from Real.contDiff_cos.contMDiff).comp (M 3)
  intro i
  fin_cases i
  · exact M 0
  · exact M 1
  · exact C.smul T
  · exact C.smul S
  · exact (M 2).neg

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_Q_reaches_every_original_nonpolar_stationary_point
#print axioms EMClassification.KNConverse.kn_actual_native_Q_product_is_continuous_from_true_coordinates
#print axioms EMClassification.KNConverse.kn_actual_Q_into_true_native_atlas_is_smooth
