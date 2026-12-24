import TOD2_REALIZATION_KN_S0_FOUR_PRODUCT_ACTUAL_RICCI_R7
import TOD2_REALIZATION_KN_ACTUAL_POSITIVE_ORIENTATION_BOX_R4
import TOD2_REALIZATION_KN_ORIGINAL_BL_OPTICAL_PRICE_R5

/-! The exact product endpoint in the corotating chart has
Ricci equal to its true electric stress. This is the producer for
the s=0 start of the off-shell converse, not an Einstein premise. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def seedPhysicalSpinIndependentSphere (q:ℝ) : ℝ := 1-q^2

set_option backward.isDefEq.respectTransparency false in
theorem seed_actual_radial_delta_first (P:Parameters) (r:ℝ) :
    HasDerivAt (radialDelta P) (2*r-2*P.M) r := by
  have h : HasDerivAt (fun z:ℝ=>z^2) (2*r) r := by simpa using hasDerivAt_pow 2 r
  have k : HasDerivAt (fun z:ℝ=>2*P.M*z) (2*P.M) r := by
    simpa only [mul_one] using (hasDerivAt_id' r).const_mul (2*P.M)
  change HasDerivAt (fun z:ℝ=>z^2+P.spin^2-2*P.M*z+P.charge^2) (2*r-2*P.M) r
  exact ((h.add_const (P.spin^2)).sub k).add_const (P.charge^2)

set_option backward.isDefEq.respectTransparency false in
theorem seed_actual_spherical_factor_first (q:ℝ) :
    HasDerivAt seedPhysicalSpinIndependentSphere (-2*q) q := by
  have h : HasDerivAt (fun z:ℝ=>z^2) (2*q) q := by simpa using hasDerivAt_pow 2 q
  change HasDerivAt ((fun _:ℝ=>1)-(fun z:ℝ=>z^2)) ((-2)*q) q
  rw [show (-2:ℝ)*q=0-(2*q) by ring]
  exact (hasDerivAt_const q (1:ℝ)).sub h

theorem kn_sZero_exact_physical_product_Einstein_electric
    (P:Parameters) (x:SpaceTimeModel) (hx:x∈actualKNPositiveOrientationBox (outer P))
    (i j:SeedIx) :
    let g := seedPhysicalProductField (radialDelta P) seedPhysicalSpinIndependentSphere
    let F : Cov2 := fun _=>actualKNSeedElectricTwo
    ricci g x i j=2*emStress g F x i j := by
  let O := actualKNPositiveOrientationBox (outer P)
  let g := seedPhysicalProductField (radialDelta P) seedPhysicalSpinIndependentSphere
  let F : Cov2 := fun _=>actualKNSeedElectricTwo
  let f' := fun r:ℝ=>2*r-2*P.M
  let s' := fun q:ℝ=> -2*q
  have Ef (y:SpaceTimeModel) (hy:y∈O) : radialDelta P (axisRead 1 y)≠0 := by
    exact (kn_original_bl_exterior_positivity_and_radial_cap P (axisRead 1 y) 0 hy.1 (by norm_num) (by norm_num)).2.1.ne'
  have Es (y:SpaceTimeModel) (hy:y∈O) : seedPhysicalSpinIndependentSphere (axisRead 2 y)≠0 := by
    have B : (-1:ℝ)<axisRead 2 y ∧ axisRead 2 y<1 := hy.2
    have h := mul_pos (sub_pos.mpr B.2) (by linarith only [B.1] : 0<1+axisRead 2 y)
    unfold seedPhysicalSpinIndependentSphere
    exact (by nlinarith only [h] : 0<1-(axisRead 2 y)^2).ne'
  have hf : HasDerivAt f' 2 (axisRead 1 x) := by
    let z := axisRead 1 x
    have D : HasDerivAt (fun r:ℝ=>2*r) 2 z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul (2:ℝ)
    change HasDerivAt (fun r:ℝ=>2*r-2*P.M) 2 z
    exact D.sub_const (2*P.M)
  have hs : HasDerivAt s' (-2) (axisRead 2 x) := by
    simpa [s'] using ((hasDerivAt_id' (axisRead 2 x)).const_mul (-2:ℝ))
  have R := seed_actual_physical_product_Ricci (radialDelta P) seedPhysicalSpinIndependentSphere
    f' s' O (kn_off_axis_actual_box_open_and_convex (outer P)).1
    (fun y _=>seed_actual_radial_delta_first P (axisRead 1 y))
    (fun y _=>seed_actual_spherical_factor_first (axisRead 2 y)) Ef Es x hx hf hs i j
  have S := kn_sZero_actual_electric_product_stress_reads_two_Ricci_blocks
    _ _ (Ef x hx) (Es x hx)
  have c := congrArg (fun A:FourMatrix=>A i j) S
  change 2*emStressPointMatrix (g x) (F x) i j=_ at c
  rw [emStressPointMatrix_is_actual] at c
  exact R.trans c.symm

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.seed_actual_radial_delta_first
#print axioms EMClassification.KNConverse.seed_actual_spherical_factor_first
#print axioms EMClassification.KNConverse.kn_sZero_exact_physical_product_Einstein_electric
