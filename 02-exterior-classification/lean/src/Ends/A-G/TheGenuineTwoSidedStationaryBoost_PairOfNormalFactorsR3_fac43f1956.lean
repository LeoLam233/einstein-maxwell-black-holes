import C30RSeatEndsTheSameGaussianArmReadsItsTwoNormalParametersAndEveryNearbyAngularLabelInBothOfItsActualChartDomainsIncludingAtTheCornerR3
import C30RSeatEndsEachCorrectedJointNormalFlightOnAnAttainedGaussianArmIsTheVerySameOriginalMaterialExponentialForAllNearbyAngularLabelsAndBothPositiveParametersR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 WedgeEdge ClassificationInput
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
def nativeMovingArmParameter (κ t:ℝ)(P:ℝ→C→C)(z:Ω×C):Ω×C:=
    ((Real.exp (κ*t)*z.1.1,z.1.2/Real.exp (κ*t)),P t z.2)

theorem nativeArmNormalCoord_stationary_relabelling_at_the_actual_time (κ t:ℝ)(P:ℝ→C→C)(i j:C)(z:Ω×C)(hi:z.2∈(chartAt Ω i).source):
    originalGaussianMovingArmChange κ t P i j (nativeArmNormalCoord i z)=nativeArmNormalCoord j (nativeMovingArmParameter κ t P z):=by
  obtain ⟨p,q,k⟩:=nativeArmNormalCoord_values i z
  obtain ⟨p',q',k'⟩:=nativeArmNormalCoord_values j (nativeMovingArmParameter κ t P z)
  obtain ⟨a,b,c⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position κ t P i j (nativeArmNormalCoord i z)
  rw [k,(chartAt Ω i).left_inv hi] at c
  ext l;fin_cases l
  · change (originalGaussianMovingArmChange κ t P i j (nativeArmNormalCoord i z)) 0=(nativeArmNormalCoord j (nativeMovingArmParameter κ t P z)) 0
    rw [a,p',p] <;> rfl
  · change (originalGaussianMovingArmChange κ t P i j (nativeArmNormalCoord i z)) 1=(nativeArmNormalCoord j (nativeMovingArmParameter κ t P z)) 1
    rw [b,q',q] <;> rfl
  · exact congrArg Prod.fst (c.trans k'.symm)
  · exact congrArg Prod.snd (c.trans k'.symm)

def originalCalibratedArmScale (up:Bool)(κ t:ℝ)(P:ℝ→C→C)(v:C→ℝ)(y:C):ℝ:=
    (if up then Real.exp (κ*t) else (Real.exp (κ*t))⁻¹)*v y/v (P t y)

def originalCalibratedArmMove (up:Bool)(κ t:ℝ)(P:ℝ→C→C)(v:C→ℝ)(z:Ω×C):Ω×C:=
    let a:=originalCalibratedArmScale up κ t P v z.2
    ((a*z.1.1,z.1.2/a),P t z.2)

theorem the_calibrated_future_and_past_original_arm_normals_transform_by_one_actual_positive_scalar_and_its_inverse_at_the_moving_label
    (up:Bool)(κ t:ℝ)(P:ℝ→C→C)(v:C→ℝ)(vp:∀y,0<v y)(z:Ω×C):
    0<originalCalibratedArmScale up κ t P v z.2 ∧
    nativeMovingArmParameter κ t P (actualOrientedArmNormalPair up v z)=
      actualOrientedArmNormalPair up v (originalCalibratedArmMove up κ t P v z):=by
  have e:=Real.exp_pos (κ*t)
  have vy: v z.2 ≠ 0:=(vp z.2).ne'
  have vq: v (P t z.2) ≠ 0:=(vp _).ne'
  cases up <;> constructor
  · exact div_pos (mul_pos (inv_pos.mpr e) (vp _)) (vp _)
  · refine Prod.ext ?_ rfl
    apply Prod.ext <;> simp only [nativeMovingArmParameter,actualOrientedArmNormalPair,originalCalibratedArmMove,originalCalibratedArmScale,Bool.false_eq_true,if_false]
    all_goals field_simp [e.ne',vy,vq] <;> ring
  · exact div_pos (mul_pos e (vp _)) (vp _)
  · refine Prod.ext ?_ rfl
    apply Prod.ext <;> simp only [nativeMovingArmParameter,actualOrientedArmNormalPair,originalCalibratedArmMove,originalCalibratedArmScale,if_true]
    all_goals field_simp [e.ne',vy,vq] <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.nativeArmNormalCoord_stationary_relabelling_at_the_actual_time
#print axioms EMClassification.C30RSeatEnds.the_calibrated_future_and_past_original_arm_normals_transform_by_one_actual_positive_scalar_and_its_inverse_at_the_moving_label
