import TOD2_NORM_ACTUAL_TWIST_ON_UNSCALED_PHYSICAL_COLLAR_R3
import TOD2_NORM_ACTUAL_FAR_TRANSVERSE_COEFFICIENT_RATE_FROM_PHASE_R3
import TOD2_NORM_ACTUAL_TRANSVERSE_VERTICAL_PRICE_IDENTITY_R3

/-! All five fields in the original planar twist formula are
now evaluated on the true unscaled collar. Its w derivative
is consequently a derivative of that true identity, not of
an unrelated extension of the boundary values. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4890
set_option maxHeartbeats 4700000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "V4" => SpaceTimeModel
local notation "pd" => normActualOrdinaryPartial

theorem norm_actual_collar_lapse_ordinary_rows
    (f:E→ℝ) (Z:ℝ) (v:NormPlane→ℝ) (a:U)
    (vr:ContDiffAt ℝ 2 v a.2)
    (fr:DifferentiableAt ℝ f (normPhysicalUnscaledTransverseCollar Z v a)) (i:Fin 2) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let y := P a
    let L := f ∘ P
    fderiv ℝ L a normTransverseVerticalDirection=pd f (endUnitAxis 2) y ∧
      fderiv ℝ L a (normTransverseHorizDirection i)=
        pd f (endUnitAxis i.castSucc) y+
          fderiv ℝ v a.2 (normTruePlanarEndpointAxis i)*pd f (endUnitAxis 2) y := by
  intro P y L
  have R := (norm_actual_physical_collar_map_is_C2 Z v a vr).differentiableAt (by decide)
  have d : fderiv ℝ L a=(fderiv ℝ f y).comp (fderiv ℝ P a) :=
    (fr.hasFDerivAt.comp a R.hasFDerivAt).fderiv
  have V : fderiv ℝ P a (1,0)=endUnitAxis 2 :=
    (norm_actual_physical_w_and_horizontal_axes Z v a (vr.differentiableAt (by decide)) 0 1).trans
      (by simp [normOriginalPlanarPhysicalPoint])
  let u := normTruePlanarEndpointAxis i
  have H : fderiv ℝ P a (0,u)=endUnitAxis i.castSucc+fderiv ℝ v a.2 u • endUnitAxis 2 := by
    rw [norm_actual_physical_w_and_horizontal_axes Z v a (vr.differentiableAt (by decide)) u 0,add_zero]
    fin_cases i <;> simp [u,normTruePlanarEndpointAxis,normOriginalPlanarPhysicalPoint]
  constructor
  · change fderiv ℝ L a (1,0)=_
    rw [d,ContinuousLinearMap.comp_apply,V]
    rfl
  · have X : normTransverseHorizDirection i=(0,u) := by
      fin_cases i <;> rfl
    rw [d,ContinuousLinearMap.comp_apply,X,H,map_add,map_smul]
    rfl

theorem norm_actual_true_collar_Omega_equals_physical_twist_at_ordinary_point
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ)
    (Z ε:ℝ) (v:NormPlane→ℝ) (a:U) (vr:ContDiffAt ℝ 2 v a.2)
    (fr:DifferentiableAt ℝ f (normPhysicalUnscaledTransverseCollar Z v a))
    (br:∀i,DifferentiableAt ℝ (fun y=>b y i) (normPhysicalUnscaledTransverseCollar Z v a))
    (f0:0<f (normPhysicalUnscaledTransverseCollar Z v a))
    (e0:0≤ε) (e1:ε≤1/48)
    (hSym:∀j k,h (normPhysicalUnscaledTransverseCollar Z v a) j k=h (normPhysicalUnscaledTransverseCollar Z v a) k j)
    (B:1/2≤b (normPhysicalUnscaledTransverseCollar Z v a) 2)
    (hh:∀i j:Ix3,|h (normPhysicalUnscaledTransverseCollar Z v a) i j-(if i=j then 1 else 0)|≤ε)
    (hq:∀i:Fin 2,|normActualTransverseShiftRatio b (normPhysicalUnscaledTransverseCollar Z v a) i|≤ε) :
    let Q := normNativeOriginalSpatialProjection
    let g : Cov2 := fun z=>normOriginalStationaryMetricBlock (f (Q z)) (b (Q z)) (h (Q z))
    let P := normPhysicalUnscaledTransverseCollar Z v
    let J := normActualNormalizedCollarNativeMark Z v
    let y := P a
    let W := sectionPullOne J (normNativeSourceTwist g 1)
    let Ω := fun i:Fin 2=>W a (normTransverseHorizDirection i)
    let D := W a normTransverseVerticalDirection
    let L := f ∘ P
    let A := normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v a
    let G := fderiv ℝ L a normTransverseVerticalDirection
    let df := fun i:Fin 2=>fderiv ℝ L a (normTransverseHorizDirection i)
    let C := normActualRawPhaseC (normActualStationaryRawPhaseField f b h y)
    let ell := normActualNativeEllOfRawWords f b h y
    Ω=D • A+C *ᵥ (df-G • A)+f y • ell := by
  intro Q g P J y W Ω D L A G df C ell
  let R := normActualNativeTwistCutWords f b h y
  let w := fun i:Fin 2=>fderiv ℝ v a.2 (normTruePlanarEndpointAxis i)
  have rows := norm_actual_true_twist_reads_both_tilted_collar_axes f b h Z v a vr fr br
  have D₀ : D=R (2:Ix3).succ := rows.1
  have H (i:Fin 2) : normTransverseHorizDirection i=(0,normTruePlanarEndpointAxis i) := by fin_cases i <;> rfl
  have Ω₀ : Ω=fun i=>R i.castSucc.succ+w i*R (2:Ix3).succ := by
    funext i
    unfold Ω
    rw [H]
    exact rows.2 i
  have G₀ : G=pd f (endUnitAxis 2) y :=
    (norm_actual_collar_lapse_ordinary_rows f Z v a vr fr 0).1
  have df₀ : df=fun i=>pd f (endUnitAxis i.castSucc) y+w i*pd f (endUnitAxis 2) y := by
    funext i
    exact (norm_actual_collar_lapse_ordinary_rows f Z v a vr fr i).2
  have s : (h y)ᵀ=h y := by ext i j;exact hSym j i
  have equiv := norm_actual_same_original_point_planar_twist f b h y ε f0 e0 e1 s B hh hq w
  rw [Ω₀,D₀,G₀,df₀]
  exact equiv

end
end EMClassification
#print axioms EMClassification.norm_actual_collar_lapse_ordinary_rows
#print axioms EMClassification.norm_actual_true_collar_Omega_equals_physical_twist_at_ordinary_point
