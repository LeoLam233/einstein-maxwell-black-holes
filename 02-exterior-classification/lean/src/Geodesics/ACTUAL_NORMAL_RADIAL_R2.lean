import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2
import GEODESIC_ACTUAL_NORMAL_BOX

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}

namespace ActualChartIVP
variable (A : ActualChartIVP G O z) {x v : SpaceTimeModel}

theorem exp_regular (hx : (x,v) ∈ A.domain) :
    ContDiffAt ℝ (1+1) (fun u => A.exp (x,u)) v :=
  (A.joint_regular hx).snd.comp v (contDiffAt_const.prodMk contDiffAt_id)

/-- At fixed base, varying only the time multiplier is the same
as scaling the initial velocity. This is uniqueness for the original
spray, and is valid for either sign of the scaling factor. -/
theorem radial_eq (hG : RegularSpray G O) (hx : (x,v) ∈ A.domain)
    {t : ℝ} (ht : |t| ≤ 1) (htx : (x,t • v) ∈ A.domain) :
    A.exp (x,t • v) = (A.unitArc (x,v) t).1 := by
  let c := A.unitArc (x,v)
  let d := A.unitArc (x,t • v)
  let f := fun s => geodesicStateScale t (c (t*s))
  have hI : Icc (0:ℝ) 1 ⊆ Icc (-1) 1 :=
    Icc_subset_Icc (by norm_num) le_rfl
  have hd : TrueGeodesicArc G O d (Icc 0 1) :=
    fun s hs => A.unitArc_true htx s (hI hs)
  have hm : MapsTo (fun s => t*s) (Icc (0:ℝ) 1) (Icc (-1) 1) := by
    intro s hs
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans ht
  have hf : TrueGeodesicArc G O f (Icc 0 1) :=
    trueGeodesicArc_scale G O c _ _ t (A.unitArc_true hx) hm
  have h0 : d 0 = f 0 := by
    simp only [d,f,c,mul_zero,A.unitArc_zero,geodesicStateScale_apply]
  have he := trueGeodesicArc_unique hG hd hf h0 (right_mem_Icc.mpr zero_le_one)
  rw [← A.unitArc_one htx]
  change (d 1).1 = (c t).1
  rw [he]
  simp only [f,mul_one,geodesicStateScale_apply]

theorem exp_zero (hG : RegularSpray G O) (hx : (x,0) ∈ A.domain) :
    A.exp (x,0) = x := by
  simpa only [zero_smul,A.unitArc_zero] using
    A.radial_eq hG hx (show |(0:ℝ)| ≤ 1 by norm_num) (by simpa using hx)

end ActualChartIVP

namespace ActualNormalBox

variable {A : ActualChartIVP G O z} (B : ActualNormalBox A) {x v : SpaceTimeModel}

theorem log_zero (hG : RegularSpray G O) (hx : x ∈ Metric.ball z B.r) :
    B.log x x = 0 := by
  have h0 : ‖(0:SpaceTimeModel)‖ < B.δ := by rw [norm_zero]; exact B.δ_pos
  exact (B.velocity_unique hx h0 (A.exp_zero hG (B.src x hx _ h0).2)).symm

theorem radial_path (hG : RegularSpray G O) (hx : x ∈ Metric.ball z B.r)
    (hv : ‖v‖ < B.δ) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    A.exp (x,t • v) = (A.unitArc (x,v) t).1 :=
  A.radial_eq hG (B.src x hx v hv).2 (abs_le.mpr ht)
    (B.radial_domain hx hv (abs_le.mpr ht))

/-- The derivative on the closed ray is read inside the interval,
including at time one; no extension of the radial identity past the
endpoints is assumed. -/
theorem radial_deriv (hG : RegularSpray G O) (hx : x ∈ Metric.ball z B.r)
    (hv : ‖v‖ < B.δ) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    fderiv ℝ (fun u => A.exp (x,u)) (t • v) v = (A.unitArc (x,v) t).2 := by
  let c := A.unitArc (x,v)
  let I := Icc (-1:ℝ) 1
  let E := fun u => A.exp (x,u)
  let F := fun s : ℝ => E (s • v)
  have hd : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const v
  have he : HasFDerivAt E (fderiv ℝ E (t • v)) (t • v) :=
    ((A.exp_regular (B.radial_domain hx hv (abs_le.mpr ht))).differentiableAt
      (by decide)).hasFDerivAt
  have hd1 : HasDerivWithinAt F (fderiv ℝ E (t • v) v) I t :=
    (he.comp_hasDerivAt_of_eq t hd rfl).hasDerivWithinAt
  let P := ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
  have hc : HasDerivAt (fun s => (c s).1) (c t).2 t :=
    P.hasFDerivAt.comp_hasDerivAt t (A.unitArc_true (B.src x hx v hv).2 t ht).2
  have hd2 : HasDerivWithinAt F (c t).2 I t :=
    hc.hasDerivWithinAt.congr_of_mem (B.radial_path hG hx hv) ht
  have hu := (uniqueDiffOn_Icc (show (-1:ℝ) < 1 by norm_num)).uniqueDiffWithinAt ht
  exact (hd1.derivWithin hu).symm.trans (hd2.derivWithin hu)

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualChartIVP.exp_regular
#print axioms EMClassification.ActualChartIVP.radial_eq
#print axioms EMClassification.ActualChartIVP.exp_zero
#print axioms EMClassification.ActualNormalBox.log_zero
#print axioms EMClassification.ActualNormalBox.radial_path
#print axioms EMClassification.ActualNormalBox.radial_deriv
