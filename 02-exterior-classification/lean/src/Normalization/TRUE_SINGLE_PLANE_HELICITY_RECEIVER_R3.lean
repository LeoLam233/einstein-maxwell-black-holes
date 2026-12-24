import TOD2_NORM_ACTUAL_SAME_PLANE_PHYSICAL_HELICITY_DEFECT_R6
import TOD2_NORM_ACTUAL_PLANE_DPHI_EQUALS_HELICITY_ROW_R4
import TOD2_NORM_COLLAR_ALL_NATIVE_WEIGHT_UNIFORM_R2
import TOD2_NORM_TRANSVERSE_MAXWELL_ENERGY_R3
import TOD2_NORM_ACTUAL_COLLAR_TWIST_PHYSICAL_GERM_R2
import TOD2_NORM_ACTUAL_PLANE_SHIFT_READS_ITS_RADIAL_GAUGE_R2

/-! C30R (2.20), entirely in the selected plane and at its
true radius. Normalize the measured native slots and the
positive original f without changing the Maxwell potential. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Topology ContDiff Matrix BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4850
set_option maxHeartbeats 4800000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "V" => SpaceTimeModel

theorem norm_actual_one_true_plane_Physical_helicity_receives_slots
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (F:Cov2)
    (Z δ K:ℝ) (z1:1≤Z) (d:0<δ) (k:1≤K)
    (small:K*Z^(-δ:ℝ)≤1/720)
    (v:X→ℝ) (φ:X→ℂ) (x:X) (vr:ContDiffAt ℝ 2 v x)
    (input:
      let P := normPhysicalUnscaledTransverseCollar Z v
      let p := P (0,x)
      let q := normActualTransverseShiftRatio b
      let R := normTransverseRadius Z x
      let a := K*R^(-δ:ℝ)
      0<f p ∧ f p≤a ∧ (h p)ᵀ=h p ∧ 1/2≤b p 2 ∧
      (∀i j:Ix3,|h p i j-(if i=j then 1 else 0)|≤a) ∧
      ∀i:Fin 2,|q p i|≤a)
    (fields:let P := normNativeOriginalSpatialProjection
      let g : Cov2 := fun z=>normOriginalStationaryMetricBlock (f (P z)) (b (P z)) (h (P z))
      let B := writtenFixedHodge g F 1
      let J := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
      let z := normActualNormalizedCollarNativeMark Z v (0,x)
      let W := (normTransverseRadius Z x)^(-1-δ/2:ℝ)
      (∀i j:Ix4,F z i j= -F z j i ∧ |F z i j|≤K*W ∧ |B z i j|≤K*W) ∧
      ∀u:X,fderiv ℝ φ x u=(chartB F (J x) (eAxis 0) (fderiv ℝ J x u):ℂ)+
        Complex.I*(chartB B (J x) (eAxis 0) (fderiv ℝ J x u):ℂ)) :
    let y := normPhysicalUnscaledTransverseCollar Z v (0,x)
    let R := normTransverseRadius Z x
    let A := normActualPhysicalTiltOnPlane (normActualTransverseShiftRatio b) Z v
    let Jf := Real.sqrt K
    let c := 32*(64:ℝ)^2*K
    let m := 180*K
    let L := 4*c*Jf+2*m+(2+4*m)*c
    ‖normTransversePhi₁ φ x+Complex.I*normTransversePhi₂ φ x‖≤L*Z^(-δ/2:ℝ)*
      (R^(-1-δ/2:ℝ)*Real.sqrt (f y)+‖A x‖/R+‖normTransversePhi₁ φ x‖+‖normTransversePhi₂ φ x‖) := by
  intro y R A Jf c m L
  let τ := K*R^(-δ:ℝ)
  let ε := R^(-δ/2:ℝ)
  let W := R^(-1-δ/2:ℝ)
  let J := normActualNormalizedCollarNativeMark Z v
  let z := J (0,x)
  let P := normNativeOriginalSpatialProjection
  let g : Cov2 := fun u=>normOriginalStationaryMetricBlock (f (P u)) (b (P u)) (h (P u))
  let B := writtenFixedHodge g F 1
  let H₀ := ‖A x‖
  have z0 : 0<Z := zero_lt_one.trans_le z1
  have r0 : 0<R := norm_transverse_physical_radius_pos Z z0 x
  have zr : Z≤R := (le_abs_self Z).trans (norm_original_transverse_radius_covers_both_coordinates Z x).1
  have r1 : 1≤R := z1.trans zr
  have k0 : 0≤K := zero_le_one.trans k
  have ε0 : 0≤ε := by unfold ε;positivity
  have ε1 : ε≤1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith only [d])
  have epsZ : ε≤Z^(-δ/2:ℝ) := Real.rpow_le_rpow_of_nonpos z0 zr (by linarith only [d])
  have τ0 : 0≤τ := by unfold τ;positivity
  have τ1 : τ≤1/720 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos z0 zr (neg_nonpos.mpr d.le)) k0).trans small
  have εsq : ε^2=R^(-δ:ℝ) := by
    unfold ε
    rw [pow_two,←Real.rpow_add r0]
    congr 1;ring
  obtain ⟨f0,ff,hs,bt,hh,hq⟩ := input
  obtain ⟨rows,φRead⟩ := fields
  have gRead : g z=normOriginalStationaryMetricBlock (f y) (b y) (h y) := by
    have e : normNativeOriginalSpatialProjection z=y := by
      change (normOriginalTailFrame.symm (normOriginalTailFrame (0,y))).2=y
      rw [normOriginalTailFrame.symm_apply_apply]
    unfold g
    rw [e]
  have hodge : B z=physicalPointDual (normOriginalStationaryMetricBlock (f y) (b y) (h y)) (F z) 1 := by
    unfold B
    rw [writtenFixedHodge_eq_physical,gRead]
  have row (i j:Ix4) : |F z i j|≤K*W ∧
      |physicalPointDual (normOriginalStationaryMetricBlock (f y) (b y) (h y)) (F z) 1 i j|≤K*W := by
    rw [←hodge]
    exact (rows i j).2
  have Hprice (i:Fin 2) : |normActualTransverseShiftOffPlane
      (normActualTransverseShiftRatio b) Z v (0,x) i|≤H₀ := by
    unfold H₀ A normActualPhysicalTiltOnPlane
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have sqrtf : Real.sqrt (f y)≤Jf*ε := by
    unfold Jf
    rw [←Real.sqrt_sq ε0,←Real.sqrt_mul k0,εsq]
    exact Real.sqrt_le_sqrt ff
  have Wε : R*W≤ε := ((norm_actual_true_plane_weight_times_powers R δ r0).2.2).le
  have Q := norm_actual_same_planar_helicity_defect_from_physical_rows b (h y) (F z) (f y)
    Z v x φ (vr.differentiableAt (by decide)) f0 ε τ R W Jf K K H₀ ε0 ε1 τ0 τ1 k0
    (by rw [εsq]) r0 (Real.rpow_nonneg r0.le _) Wε (Real.sqrt_nonneg _) sqrtf
    k0 (norm_nonneg _) hs bt hh hq (fun i j=>(rows i j).1) row Hprice
    (fun u=>by
      rw [←hodge]
      exact norm_actual_real_planar_dPhi_is_same_offplane_field_row F B Z v x φ z0 vr φRead u)
  change ‖normTransversePhi₁ φ x+Complex.I*normTransversePhi₂ φ x‖≤
    L*ε*(W*Real.sqrt (f y)+H₀/R+‖normTransversePhi₁ φ x‖+‖normTransversePhi₂ φ x‖) at Q
  exact Q.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left epsZ (by unfold L c m;positivity))
    (by positivity))

end
end EMClassification
#print axioms EMClassification.norm_actual_one_true_plane_Physical_helicity_receives_slots
