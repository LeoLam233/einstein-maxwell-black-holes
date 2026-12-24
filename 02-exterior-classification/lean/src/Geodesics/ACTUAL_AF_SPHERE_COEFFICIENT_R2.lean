import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import GEODESIC_ACTUAL_CONNECTOR_CROSSINGS_R2
import GEODESIC_ACTUAL_AF_NORMAL_ERROR

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

open scoped ContDiff
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

abbrev endJ (x : SpaceModel) : EndDerivative := mfderiv CutModel STModel H.selectedEnd.ι x
abbrev endA (x v : SpaceModel) :=
  let p := H.selectedEnd.ι x
  immersionA (coordTensor H.g p) (H.endMap p) x v

theorem center_forward (p : M) (v : TVec p) : chartForward p p v = v :=
  congrArg (fun J : SpaceTimeModel →L[ℝ] SpaceTimeModel => J v)
    (mfderiv_extChartAt_self (I:=STModel) (x:=p))

theorem center_metric (p : M) (v w : SpaceTimeModel) :
    chartB (coordTensor H.g p) (extChartAt STModel p p) v w = H.g p v w := by
  have he (u : SpaceTimeModel) : chartBackward p p u = u :=
    (congrArg (chartBackward p p) (center_forward p u).symm).trans
      (chartBackward_forward p p (mem_extChartAt_source p) u)
  rw [chartB_read_at_source H.g p p (mem_extChartAt_source p),he,he]

theorem endJ_center {x : SpaceModel} (hx : H.R < ‖x‖) :
    fderiv ℝ (H.endMap (H.selectedEnd.ι x)) x = H.endJ x := by
  let p := H.selectedEnd.ι x
  have he := mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (mem_chart_source SpaceTimeModel p)
  apply ContinuousLinearMap.ext
  intro v
  rw [endMap,← mfderiv_eq_fderiv,mfderiv_comp x he (H.tailCut_diff hx)]
  exact center_forward p (H.endJ x v)

theorem endA_normal {x : SpaceModel} (hx : H.R < ‖x‖) (v : SpaceModel) :
    H.g (H.selectedEnd.ι x) (H.selectedEnd.normal x) (H.endA x v) =
      -endMatrixPair (H.endSecond x) v v := by
  let p := H.selectedEnd.ι x
  let n := H.selectedEnd.normal x
  have hj := H.endMap_smooth p hx (mem_extChartAt_source p)
  have h := secondCoord_pair hj (coordTensor H.g p) (fun _ => chartForward p p n) v
  change endMatrixPair (H.endSecond x) v v =
    -chartB (coordTensor H.g p) (extChartAt STModel p p) (chartForward p p n) (H.endA x v) at h
  rw [center_forward p n] at h
  exact (H.center_metric p n (H.endA x v)).symm.trans (neg_eq_iff_eq_neg.mp h.symm)

theorem endA_spatial {x : SpaceModel} (hx : H.R < ‖x‖) (w v : SpaceModel) :
    H.g (H.selectedEnd.ι x) (H.endJ x w) (H.endA x v) =
        endMatrixPair (endMatrixDiff H.endMetric x v) w v -
        endMatrixPair (endMatrixDiff H.endMetric x w) v v / 2 := by
  let p := H.selectedEnd.ι x
  have h := H.endA_tangential p hx (mem_extChartAt_source p) w v
  rw [H.endJ_center hx] at h
  exact (H.center_metric p (H.endJ x w) (H.endA x v)).symm.trans h

theorem endFrame {x : SpaceModel} (hx : H.R < ‖x‖) (hf : H.TailFloor x) :
    ActualSpacelikeFrame (H.g (H.selectedEnd.ι x)) (H.endJ x) (H.selectedEnd.normal x) := by
  have h := H.selectedEnd.normal_actual x (H.beyond_original_radius.trans hx)
  refine ⟨actualMetric_symmetry H.g H.lorentz _,h.1,h.2.2,?_⟩
  intro v
  have hq := hf 0 v
  rw [H.tailSpatial_metric 0 hx] at hq
  exact hq

/-- A uniform radius choice, made before the choice of any sheet or connector. -/
structure GoodSphere (R : ℝ) : Prop where
  far : H.R < R
  closed : IsClosed (H.closedTube R)
  floor : ∀ a : ActualEndUnitSphere, H.TailFloor (R • a.val)
  control : ∀ (a : ActualEndUnitSphere) (i j : Ix3),
    ‖fderiv ℝ (fun y => H.endMetric y i j) (R • a.val)‖ ≤ (1/100:ℝ) / R ∧
      |H.endSecond (R • a.val) i j| ≤ (1/100:ℝ) / R

theorem goodSphere_eventually : ∀ᶠ R in atTop, H.GoodSphere R := by
  obtain ⟨A,hA,hcl⟩ := H.closedTube_eventually
  obtain ⟨B,_,hf⟩ := H.tailSpatial_floor
  obtain ⟨C,_,hh⟩ := H.selectedEnd.af.common_first_radius (δ:=1/100) (by norm_num)
  filter_upwards [eventually_ge_atTop A,eventually_gt_atTop B,eventually_gt_atTop C] with R ha hb hc
  have hR := hA.trans_le ha
  refine ⟨hR,hcl R ha,fun a => hf _ (hb.trans_eq (H.actualSphereRadius_eq hR a).symm),?_⟩
  intro a i j
  have h := hh (R • a.val) (hc.trans_eq (H.actualSphereRadius_eq hR a).symm) i j
  rw [H.actualSphereRadius_eq hR a] at h
  exact h

def endSphereAcc (R : ℝ) (a : ActualEndUnitSphere) (v : SpaceModel) : SpaceTimeModel :=
  H.endA (R • a.val) v - (‖v‖^2 / R) • H.endJ (R • a.val) a.val

variable {H} {R : ℝ}

theorem GoodSphere.boundary_coefficient (h : H.GoodSphere R) (a : ActualEndUnitSphere)
    (k : SpaceTimeModel)
    (hk : H.g (H.selectedEnd.ι (R • a.val)) k k = 0)
    (hn : ∀ w, inner ℝ a.val w = 0 →
      H.g (H.selectedEnd.ι (R • a.val)) k (H.endJ (R • a.val) w) = 0)
    (hβ : H.g (H.selectedEnd.ι (R • a.val)) k (H.endJ (R • a.val) a.val) ≠ 0)
    (v : SpaceModel) :
    let B := H.g (H.selectedEnd.ι (R • a.val))
    (B k (H.endJ (R • a.val) a.val))⁻¹ * B k (H.endSphereAcc R a v) ≤ -(‖v‖^2 / (2*R)) := by
  let x := R • a.val
  have hx := h.far.trans_eq (H.actualSphereRadius_eq h.far a).symm
  have hr : 0 < R := H.actualSphereRadius_pos h.far
  have he := actual_normalized_AF_error (H.endFrame hx (h.floor a))
    (h:=H.endMetric) (K:=H.endSecond) (x:=x) (c:=(1/100:ℝ) / R) (by positivity)
    (fun i j => (h.control a i j).1) (fun i j => (h.control a i j).2)
    a k (H.endA x v) v hk hn hβ (H.endA_normal hx v) (fun w => H.endA_spatial hx w v)
  let B : ChartBilinear := H.g (H.selectedEnd.ι x)
  have hb : B k (H.endJ x a.val) ≠ 0 := hβ
  change (B k (H.endJ x a.val))⁻¹ * B k (H.endSphereAcc R a v) ≤ -(‖v‖^2 / (2*R))
  rw [endSphereAcc,map_sub,map_smul,smul_eq_mul,mul_sub,
    mul_comm (‖v‖^2 / R),inv_mul_cancel_left₀ hb]
  have hle := (le_abs_self _).trans he
  refine (sub_le_sub hle (le_refl (‖v‖^2 / R))).trans ?_
  field_simp
  nlinarith [sq_nonneg ‖v‖]


theorem actual_radial_boundary_sign {β y R : ℝ} (hr : 0 < R) {v : SpaceModel} (hv : v ≠ 0)
    (he : β⁻¹ * y ≤ -(‖v‖^2 / (2*R))) :
    (β < 0 → 0 < y) ∧ (0 < β → y < 0) := by
  have h0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hn := he.trans_lt (neg_neg_of_pos (by positivity))
  constructor
  · intro hβ
    exact (mul_neg_iff.mp hn).resolve_left (fun h => (inv_lt_zero.mpr hβ).not_gt h.1) |>.2
  · intro hβ
    exact (mul_neg_iff.mp hn).resolve_right (fun h => (inv_pos.mpr hβ).not_gt h.1) |>.2

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.center_forward
#print axioms EMClassification.ClassificationInput.center_metric
#print axioms EMClassification.ClassificationInput.endJ_center
#print axioms EMClassification.ClassificationInput.endA_normal
#print axioms EMClassification.ClassificationInput.endA_spatial
#print axioms EMClassification.ClassificationInput.endFrame
#print axioms EMClassification.ClassificationInput.goodSphere_eventually
#print axioms EMClassification.ClassificationInput.GoodSphere.boundary_coefficient
#print axioms EMClassification.ClassificationInput.actual_radial_boundary_sign
