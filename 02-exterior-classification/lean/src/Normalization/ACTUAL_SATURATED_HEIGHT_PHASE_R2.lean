import TOD2_NORM_TRANSVERSE_NORMALIZED_COLLAR_MAP
import TOD2_NORM_SCALED_SMOOTH_HEIGHT_STRIP_R5
import TOD2_NORM_HEIGHT_RESIDUAL_C2_R5
import TOD2_NORM_WEIGHTED_FINITE_AFFINE_JETS_R2

/-! A saturated Banach-space path is evaluated at an actual
original far Cartesian point. Only the trial height is
saturated; the true q of the metric is never changed there.
The derivative of the exact smooth saturation is in [0,1]. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4380
set_option maxHeartbeats 2600000
local notation "E" => SpaceModel
local notation "X" => NormPlane

def normOriginalPlanarPhysicalPoint (x : X) (z : ℝ) : E :=
  x.1 • endUnitAxis (0:Ix3)+x.2 • endUnitAxis (1:Ix3)+z • endUnitAxis (2:Ix3)

def normOriginalHeightPhasePoint (Z : ℝ) (u : HeightPhase) : E :=
  let s := u.1
  let x := u.2.1
  let R := normTransverseRadius Z (s • x)
  normOriginalPlanarPhysicalPoint (s • x) (Z+normSmoothScaledHeight R u.2.2)

def normOriginalSaturatedHeightActual (q : E→Fin 2→ℝ) (Z : ℝ) (u : HeightPhase) : ℝ :=
  let z := normOriginalHeightPhasePoint Z u
  (-(u.2.1.1*q z 0+u.2.1.2*q z 1))

theorem norm_original_planarPhysicalPoint_radius (x : X) (z : ℝ) :
    ‖normOriginalPlanarPhysicalPoint x z‖=normTransverseRadius z x := by
  have h := norm_physical_transverse_collar_point_exact_radius z (fun _=>0) ((0:ℝ),x)
  simpa only [normPhysicalTransverseCollarPoint,zero_mul,add_zero,normOriginalPlanarPhysicalPoint] using h

theorem norm_original_height_phasePoint_actual_far (Z : ℝ) (hZ : 0<Z) (u : HeightPhase) :
    let R := normTransverseRadius Z (u.1 • u.2.1)
    Z/2≤‖normOriginalHeightPhasePoint Z u‖ ∧
    R/2≤‖normOriginalHeightPhasePoint Z u‖ ∧ ‖normOriginalHeightPhasePoint Z u‖≤(3/2)*R := by
  intro R
  let h := normSmoothScaledHeight R u.2.2
  have R0 : 0<R := norm_transverse_radius_positive Z hZ _
  have near : |h|≤R/2 := norm_smooth_scaledHeight_outer_radius R _ R0
  have S := norm_original_transverse_physical_radial_strip Z u.2.1 u.1 h near
  have larger : Z≤R := by
    unfold R normTransverseRadius
    conv_lhs => rw [←Real.sqrt_sq hZ.le]
    apply Real.sqrt_le_sqrt
    nlinarith only [sq_nonneg (u.1 • u.2.1).1,sq_nonneg (u.1 • u.2.1).2]
  unfold normOriginalHeightPhasePoint
  rw [norm_original_planarPhysicalPoint_radius]
  exact ⟨(div_le_div_of_nonneg_right larger (by norm_num)).trans S.1,S.1,S.2⟩

theorem norm_smooth_scaledHeight_true_y_derivative (R y : ℝ) (r0 : 0<R) :
    HasDerivAt (normSmoothScaledHeight R) (smoothHeightSlope (y/R)) y := by
  have d : HasDerivAt (fun v:ℝ=>v/R) R⁻¹ y := by
    simpa only [div_eq_mul_inv,one_mul,id_eq] using (hasDerivAt_id y).mul_const R⁻¹
  have h := ((smoothHeightSat_hasDerivAt (y/R)).comp y d).const_mul R
  apply h.congr_deriv
  rw [show R*(smoothHeightSlope (y/R)*R⁻¹)=
    (R*R⁻¹)*smoothHeightSlope (y/R) by ring,mul_inv_cancel₀ r0.ne',one_mul]

theorem norm_original_phasePoint_scalar_y_read
    (Z t : ℝ) (hZ : 0<Z) (x : X) (y : ℝ) :
    let R := normTransverseRadius Z (t • x)
    HasDerivAt (fun z:ℝ=>normOriginalHeightPhasePoint Z (t,(x,z)))
      (smoothHeightSlope (y/R) • endUnitAxis (2:Ix3)) y := by
  intro R
  have d := (norm_smooth_scaledHeight_true_y_derivative R y
    (norm_transverse_radius_positive Z hZ _)).const_add Z
  exact ((d.smul_const (endUnitAxis (2:Ix3))).const_add
    ((t • x).1 • endUnitAxis (0:Ix3)+(t • x).2 • endUnitAxis (1:Ix3)))

theorem norm_original_phasePoint_contDiff_two
    (Z : ℝ) (hZ : 0<Z) :
    ContDiff ℝ (1+1) (normOriginalHeightPhasePoint Z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  let sx := fun p:HeightPhase=>p.1 • p.2.1
  have sxD : ContDiffAt ℝ (1+1) sx u :=
    contDiffAt_fst.smul (contDiffAt_fst.comp u contDiffAt_snd)
  let R := fun p:HeightPhase=>normTransverseRadius Z (sx p)
  have Rd : ContDiffAt ℝ (1+1) R u := by
    have pol : ContDiffAt ℝ (1+1) (fun x:X=>Z^2+x.1^2+x.2^2) (sx u) := by
      exact (contDiffAt_const.add (contDiffAt_fst.pow 2)).add (contDiffAt_snd.pow 2)
    exact (pol.sqrt (by nlinarith only [sq_pos_of_pos hZ,sq_nonneg (sx u).1,sq_nonneg (sx u).2])).comp u sxD
  have r0 : 0<R u := norm_transverse_radius_positive Z hZ _
  let h := fun p:HeightPhase=>normSmoothScaledHeight (R p) p.2.2
  have yd : ContDiffAt ℝ (1+1) (fun p:HeightPhase=>p.2.2) u :=
    contDiffAt_snd.comp u contDiffAt_snd
  have hd : ContDiffAt ℝ (1+1) h u :=
    ContDiffAt.comp (g:=fun p:ℝ×ℝ=>normSmoothScaledHeight p.1 p.2)
      (f:=fun p:HeightPhase=>(R p,p.2.2)) u
      (norm_smooth_scaledHeight_contDiffAt_two (R u) u.2.2 r0) (Rd.prodMk yd)
  have ad : ContDiffAt ℝ (1+1) (fun p=> (sx p).1) u := contDiffAt_fst.comp u sxD
  have bd : ContDiffAt ℝ (1+1) (fun p=> (sx p).2) u := contDiffAt_snd.comp u sxD
  exact ((ad.smul contDiffAt_const).add (bd.smul contDiffAt_const)).add
    ((contDiffAt_const.add hd).smul contDiffAt_const)

theorem norm_original_saturated_F_C2_of_actual_far_q
    (q : E→Fin 2→ℝ) (Z A : ℝ) (hZ : 0<Z) (large : A<Z/2)
    (hq : ∀p:E,A<‖p‖→∀i:Fin 2,ContDiffAt ℝ (1+1) (fun r=>q r i) p) :
    ContDiff ℝ (1+1) (normOriginalSaturatedHeightActual q Z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  have reg : ContDiffAt ℝ (1+1) (normOriginalHeightPhasePoint Z) u :=
    (norm_original_phasePoint_contDiff_two Z hZ).contDiffAt
  have pt : A<‖normOriginalHeightPhasePoint Z u‖ :=
    large.trans_le (norm_original_height_phasePoint_actual_far Z hZ u).1
  have D (i : Fin 2) : ContDiffAt ℝ (1+1) (fun v=>q (normOriginalHeightPhasePoint Z v) i) u :=
    ContDiffAt.comp (g:=fun r=>q r i) (f:=normOriginalHeightPhasePoint Z) u (hq _ pt i) reg
  have x : ContDiffAt ℝ (1+1) (fun v:HeightPhase=>v.2.1) u :=
    contDiffAt_fst.comp u contDiffAt_snd
  have x₀ : ContDiffAt ℝ (1+1) (fun v:HeightPhase=>v.2.1.1) u := contDiffAt_fst.comp u x
  have x₁ : ContDiffAt ℝ (1+1) (fun v:HeightPhase=>v.2.1.2) u := contDiffAt_snd.comp u x
  exact ((x₀.mul (D 0)).add (x₁.mul (D 1))).neg

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_original_height_phasePoint_actual_far
#print axioms EMClassification.RadialLiftIVP.norm_original_phasePoint_scalar_y_read
#print axioms EMClassification.RadialLiftIVP.norm_original_saturated_F_C2_of_actual_far_q

