import TOD2_NORM_TRUE_PLANE_RAW_PHASE_OPEN_SUPPORT_R3
import TOD2_NORM_TRUE_COLLAR_D_O_PHYSICAL_GERMS
import TOD2_NORM_PHYSICAL_PLANAR_C_ELL_D_PRICE_R3

/-! The six scalar and matrix arguments of the Stokes receipt
are actual restrictions of the original spacetime phase. This
receipt supplies their regularity and exact D/G values without
taking differentiability of any abstract integrated slot. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Topology ContDiff Matrix
noncomputable section
set_option maxRecDepth 4780
set_option maxHeartbeats 4300000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder
local notation "w" => normTransverseVerticalDirection
local notation "d" => normActualOrdinaryPartial

theorem norm_true_plane_native_Stokes_scalar_fields_are_regular
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (Z:ℝ) (v:X→ℝ)
    (vr:ContDiff ℝ 2 v)
    (native:
      let P := normPhysicalUnscaledTransverseCollar Z v
      let q := normActualTransverseShiftRatio b
      let C := fun y=>normActualRawPhaseC (normActualStationaryRawPhaseField f b h y)
      let ell := normActualNativeEllOfRawWords f b h
      let W := normActualNativeTwistCutWords f b h
      ∀x:X,
        ContDiffAt ℝ 2 f (P (0,x)) ∧
        (∀i:Fin 2,ContDiffAt ℝ 1 (fun y=>q y i) (P (0,x))) ∧
        (∀i j:Fin 2,ContDiffAt ℝ 1 (fun y=>C y i j) (P (0,x))) ∧
        (∀i:Fin 2,ContDiffAt ℝ 1 (fun y=>ell y i) (P (0,x))) ∧
        ContDiffAt ℝ 1 (fun y=>W y (2:Ix3).succ) (P (0,x)) ∧
        (∀i:Ix3,DifferentiableAt ℝ (fun y=>b y i) (P (0,x)))) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let J := normActualNormalizedCollarNativeMark Z v
    let g : Cov2 := fun z=>let y := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f y) (b y) (h y)
    let L := fun x:X=>f (P (0,x))
    let D := fun x:X=>sectionPullOne J (normNativeSourceTwist g 1) (0,x) w
    let G := fun x:X=>fderiv ℝ (f∘P) (0,x) w
    let A := normActualPhysicalTiltOnPlane (normActualTransverseShiftRatio b) Z v
    let C := fun x=>normActualRawPhaseC (normActualStationaryRawPhaseField f b h (P (0,x)))
    let ell := fun x=>normActualNativeEllOfRawWords f b h (P (0,x))
    ContDiff ℝ 2 L ∧ ContDiff ℝ 1 D ∧ ContDiff ℝ 1 G ∧ ContDiff ℝ 1 A ∧
      (∀i j,ContDiff ℝ 1 (fun x=>C x i j)) ∧ Continuous (fun x=>(ell x 0,ell x 1)) ∧
      ∀x:X,D x=normActualNativeTwistCutWords f b h (P (0,x)) (2:Ix3).succ ∧
      G x=d f (endUnitAxis 2) (P (0,x)) := by
  intro P J g L D G A C ell
  let I : X→L[ℝ]U := ContinuousLinearMap.inr ℝ ℝ X
  have cr (x:X) : ContDiffAt ℝ 2 P (0,x) :=
    norm_actual_physical_collar_map_is_C2 Z v (0,x) vr.contDiffAt
  have ir : ContDiff ℝ 2 I := I.contDiff
  have pr (x:X) : ContDiffAt ℝ 2 (P∘I) x := (cr x).comp x ir.contDiffAt
  have ellc (i:Fin 2) : ContDiff ℝ 1 (fun x=>ell x i) := contDiff_iff_contDiffAt.mpr (fun x=>
    ((native x).2.2.2.1 i).comp x ((pr x).of_le (by decide)))
  have read (x:X) : D x=normActualNativeTwistCutWords f b h (P (0,x)) (2:Ix3).succ ∧
      G x=d f (endUnitAxis 2) (P (0,x)) := by
    have d0 := (((native x).1).differentiableAt (by decide))
    exact ⟨(norm_actual_true_twist_reads_both_tilted_collar_axes f b h Z v (0,x)
        vr.contDiffAt d0 (native x).2.2.2.2.2).1,
      norm_actual_physical_vert_reads_native_at f Z v (0,x) vr.contDiffAt d0⟩
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x=>(native x).1.comp x (pr x)),?_,?_,
    norm_actual_real_planar_tilt_C1 _ Z v vr (fun x=>(native x).2.1),
    fun i j=>contDiff_iff_contDiffAt.mpr (fun x=>(native x).2.2.1 i j |>.comp x ((pr x).of_le (by decide))),
    (ellc 0).continuous.prodMk (ellc 1).continuous,read⟩
  · have e : D=(fun x=>normActualNativeTwistCutWords f b h (P (0,x)) (2:Ix3).succ) :=
      funext fun x=>(read x).1
    rw [e]
    exact contDiff_iff_contDiffAt.mpr (fun x=>(native x).2.2.2.2.1.comp x ((pr x).of_le (by decide)))
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    have J : ContDiffAt ℝ 2 (f∘P) (0,x) := (native x).1.comp (0,x) (cr x)
    have c := J.fderiv_right (m:=1) (by decide)
    exact (c.clm_apply contDiffAt_const).comp x (ir.contDiffAt.of_le (by decide))

theorem norm_true_plane_actual_Maxwell_row_norm_le_U
    (φ:X→ℂ) (x:X) (i:Fin 2) :
    ‖fderiv ℝ φ x (normTruePlanarEndpointAxis i)‖≤
      Real.sqrt (Complex.normSq (normTransversePhi₁ φ x)+Complex.normSq (normTransversePhi₂ φ x)) := by
  rw [Complex.norm_def]
  apply Real.sqrt_le_sqrt
  fin_cases i
  · change Complex.normSq (normTransversePhi₁ φ x)≤_
    exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
  · change Complex.normSq (normTransversePhi₂ φ x)≤_
    exact le_add_of_nonneg_left (Complex.normSq_nonneg _)

end
end EMClassification
#print axioms EMClassification.norm_true_plane_native_Stokes_scalar_fields_are_regular
#print axioms EMClassification.norm_true_plane_actual_Maxwell_row_norm_le_U
