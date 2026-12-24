import TOD2_REALIZATION_KN_ACTUAL_Q_EXPLICIT_PENCIL_RADIAL_SHEAR_R7
import TOD2_REALIZATION_KN_ACTUAL_DYONIC_ON_WHOLE_OPEN_Q_COLLAR_R2

/-! Through the actual root, the physical signed q electrovac
coefficient is the identical signed electric/magnetic pencil that
was constructed from the global native forms. -/
namespace EMClassification.KNConverse
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_explicit_Q_native_rational_pencil_analytic
    (a Qe Qm:ℝ) (x:SpaceTimeModel) (hr:0<axisRead 1 x) (i j:Ix4) :
    AnalyticAt ℝ (fun y=>knActualExplicitQFaraday a Qe Qm y i j) x := by
  have R := (axisRead 1).analyticAt x
  have Q := (axisRead 2).analyticAt x
  have K (c:ℝ) : AnalyticAt ℝ (fun _:SpaceTimeModel=>c) x:=analyticAt_const
  let r:=fun y:SpaceTimeModel=>axisRead 1 y
  let q:=fun y:SpaceTimeModel=>axisRead 2 y
  let S:=fun y=>knNativeSigma a (r y) (-q y)
  let Z:=fun y=>knActualQWedge (knActualQOne 1) (knActualQEta a (q y)) i j
  let X:=fun y=>knActualQWedge (knActualQOne 2) (knActualQXi (r y) a) i j
  have e (k:Ix4) : AnalyticAt ℝ (fun y=>knActualQEta a (q y) k) x := by
    unfold knActualQEta
    exact (K _).sub (((K a).mul ((K 1).sub (Q.pow 2))).mul (K _))
  have b (k:Ix4) : AnalyticAt ℝ (fun y=>knActualQXi (r y) a k) x := by
    unfold knActualQXi
    exact (((R.pow 2).add (K (a^2))).mul (K _)).sub (K _)
  have ZA : AnalyticAt ℝ Z x := ((K _).mul (e j)).sub ((K _).mul (e i))
  have XA : AnalyticAt ℝ X x := ((K _).mul (b j)).sub ((K _).mul (b i))
  have SA : AnalyticAt ℝ S x := (R.pow 2).add ((K (a^2)).mul (Q.neg.pow 2))
  have sn:S x≠0 := by
    unfold S knNativeSigma r q
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  have D := (R.pow 2).sub ((K (a^2)).mul (Q.pow 2))
  have E := (((K 2).mul (K a)).mul R).mul Q.neg
  exact ((K Qe).mul (((D.mul ZA).add (E.mul XA)).div (SA.pow 2) (pow_ne_zero _ sn))).add
    ((K Qm).mul (((E.neg.mul ZA).add (D.mul XA)).div (SA.pow 2) (pow_ne_zero _ sn)))

theorem kn_actual_explicit_Q_pencil_equals_original_signed_charge_through_the_same_root
    (P:Parameters) (ε Qe Qm ρ:ℝ) (C:P.charge=physicalTotalKNCharge Qe Qm)
    (ε2:ε^2=1) (ρ0:0<ρ) (ρp:ρ<outer P)
    (x:SpaceTimeModel) (hx:x∈knActualSignedQCollarOpen P ρ) :
    knActualExplicitQFaraday P.spin Qe Qm x=knActualSignedQDyonic P ε Qe Qm x := by
  let d:=axisRead 1 x-outer P
  let u:=knActualSignedQRootLine x (-d)
  let z:=knActualSignedQRootLine u
  have rU : axisRead 1 u=outer P := by
    rw [show u=knActualSignedQRootLine x (-d) from rfl,(kn_actual_signed_Q_root_line_reads_radial x (-d)).1]
    unfold d
    ring
  have Q (s:ℝ) : 0<1-(axisRead 2 (z s))^2 := by
    rw [(kn_actual_signed_Q_root_line_reads_radial u s).2,
      show axisRead 2 u=axisRead 2 x from (kn_actual_signed_Q_root_line_reads_radial x (-d)).2]
    exact hx.2
  have RR (s:ℝ) : axisRead 1 (z s)=outer P+s :=
    (kn_actual_signed_Q_root_line_reads_radial u s).1.trans (congrArg (·+s) rU)
  have R (s:ℝ) (hs:s∈Ioo (-ρ) ρ) : 0<axisRead 1 (z s) := by
    rw [RR]
    linarith only [hs.1,ρp]
  have dI:d∈Ioo (-ρ) ρ:=⟨by unfold d; linarith only [hx.1.1],by unfold d; linarith only [hx.1.2]⟩
  have Z : z d=x := by
    change (x+(-d) • eAxis 1)+d • eAxis 1=x
    rw [add_assoc,←add_smul,neg_add_cancel,zero_smul,add_zero]
  have zA (s:ℝ) : AnalyticAt ℝ z s := by
    change AnalyticAt ℝ (fun s:ℝ=>u+(ContinuousLinearMap.toSpanSingleton ℝ (eAxis 1)) s) s
    exact analyticAt_const.add ((ContinuousLinearMap.toSpanSingleton ℝ (eAxis 1)).analyticAt s)
  ext i j
  have diff : AnalyticOnNhd ℝ (fun s=>
      knActualExplicitQFaraday P.spin Qe Qm (z s) i j-knActualSignedQDyonic P ε Qe Qm (z s) i j)
      (Ioo (-ρ) ρ) := by
    intro s hs
    exact ((kn_actual_explicit_Q_native_rational_pencil_analytic P.spin Qe Qm (z s) (R s hs) i j).comp (zA s)).sub
      ((kn_actual_signed_Q_dyonic_analytic P ε Qe Qm ε2 (z s) (R s hs) (Q s) i j).comp (zA s))
  have ext (s:ℝ) (hs:s∈Ioo (0:ℝ) ρ) : z s∈actualKNPositiveOrientationBox (outer P) := by
    change outer P<axisRead 1 (z s) ∧ axisRead 2 (z s)∈Ioo (-1:ℝ) 1
    rw [RR]
    have C := Q s
    exact ⟨lt_add_of_pos_right _ hs.1,
      ⟨by nlinarith only [C,sq_nonneg (axisRead 2 (z s)+1)],
      by nlinarith only [C,sq_nonneg (axisRead 2 (z s)-1)]⟩⟩
  have E := original_signed_analytic_row_continues_from_physical_exterior _ ρ ρ0 diff
    (fun s hs=>sub_eq_zero.mpr (congrArg (fun K:Matrix Ix4 Ix4 ℝ=>K i j)
      (kn_actual_explicit_Q_dyonic_is_original_signed_on_true_overlap P ε Qe Qm C ε2 (z s) (ext s hs)).symm)) d dI
  have D := sub_eq_zero.mp E
  rw [Z] at D
  exact D

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_explicit_Q_native_rational_pencil_analytic
#print axioms EMClassification.KNConverse.kn_actual_explicit_Q_pencil_equals_original_signed_charge_through_the_same_root
