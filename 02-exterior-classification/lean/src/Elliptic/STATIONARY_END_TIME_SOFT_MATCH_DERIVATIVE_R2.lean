import TOD4_STATIONARY_END_TIME_SOFT_MATCH

/-! The convexity used for genuine temporal covectors is
pointwise. No stationarity of either past cone or cutoff enters
the scalar chain rule; only the original phases are evaluated. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ActualStationarySmoothAbs.mixWeight (m : ActualStationarySmoothAbs) (u v : ℝ) : ℝ :=
  (1+m.deriv (u-v))/2

theorem ActualStationarySmoothAbs.mixWeight_unit
    (m : ActualStationarySmoothAbs) (u v : ℝ) : m.mixWeight u v∈Icc (0:ℝ) 1 := by
  have h := m.derivativeBounds (u-v)
  unfold ActualStationarySmoothAbs.mixWeight
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem ActualStationarySmoothAbs.softMax_hasSameConvexDerivative
    (m : ActualStationarySmoothAbs) {x : E} {u v : E→ℝ} {U V : E→L[ℝ]ℝ}
    (uD : HasFDerivAt u U x) (vD : HasFDerivAt v V x) :
    let a := m.mixWeight (u x) (v x)
    HasFDerivAt (fun y=>m.softMax (u y) (v y)) (a • U+(1-a) • V) x := by
  intro a
  have q := (m.hasDeriv (u x-v x)).comp_hasFDerivAt x (uD.sub vD)
  have h := ((uD.add vD).add q).const_smul (2⁻¹:ℝ)
  convert h using 1
  · funext y
    change (u y+v y+m.value (u y-v y))/2=2⁻¹*(u y+v y+m.value (u y-v y))
    ring
  · ext y
    simp only [_root_.add_apply,
      smul_apply,sub_apply,smul_eq_mul]
    unfold a ActualStationarySmoothAbs.mixWeight
    ring

theorem ActualStationarySmoothAbs.softMin_hasSameConvexDerivative
    (m : ActualStationarySmoothAbs) {x : E} {u v : E→ℝ} {U V : E→L[ℝ]ℝ}
    (uD : HasFDerivAt u U x) (vD : HasFDerivAt v V x) :
    let a := m.mixWeight (-u x) (-v x)
    HasFDerivAt (fun y=>m.softMin (u y) (v y)) (a • U+(1-a) • V) x := by
  intro a
  have h := (m.softMax_hasSameConvexDerivative uD.neg vD.neg).neg
  change HasFDerivAt (fun y=>m.softMin (u y) (v y)) (-(a • (-U)+(1-a) • (-V))) x at h
  have D : -(a • (-U)+(1-a) • (-V))=a • U+(1-a) • V := by
    ext y
    simp only [neg_apply,_root_.add_apply,smul_apply,smul_eq_mul]
    ring
  exact D ▸ h

theorem ActualStationarySmoothAbs.softMax_derivative_keeps_actual_convex_cone
    (m : ActualStationarySmoothAbs) {x : E} {u v : E→ℝ} {U V : E→L[ℝ]ℝ}
    (uD : HasFDerivAt u U x) (vD : HasFDerivAt v V x)
    (C : Set (E→L[ℝ]ℝ)) (cv : Convex ℝ C) (hU : U∈C) (hV : V∈C) :
    fderiv ℝ (fun y=>m.softMax (u y) (v y)) x∈C := by
  let a := m.mixWeight (u x) (v x)
  have A := m.mixWeight_unit (u x) (v x)
  rw [(m.softMax_hasSameConvexDerivative uD vD).fderiv]
  exact cv hU hV A.1 (sub_nonneg.mpr A.2) (by ring : a+(1-a)=1)

theorem ActualStationarySmoothAbs.softMin_derivative_keeps_actual_convex_cone
    (m : ActualStationarySmoothAbs) {x : E} {u v : E→ℝ} {U V : E→L[ℝ]ℝ}
    (uD : HasFDerivAt u U x) (vD : HasFDerivAt v V x)
    (C : Set (E→L[ℝ]ℝ)) (cv : Convex ℝ C) (hU : U∈C) (hV : V∈C) :
    fderiv ℝ (fun y=>m.softMin (u y) (v y)) x∈C := by
  let a := m.mixWeight (-u x) (-v x)
  have A := m.mixWeight_unit (-u x) (-v x)
  rw [(m.softMin_hasSameConvexDerivative uD vD).fderiv]
  exact cv hU hV A.1 (sub_nonneg.mpr A.2) (by ring : a+(1-a)=1)

theorem ActualStationarySmoothAbs.matchTime_fderiv_preserves_same_temporal_cone
    (m : ActualStationarySmoothAbs) {x : E} {t u a b : E→ℝ}
    (T : DifferentiableAt ℝ t x) (U : DifferentiableAt ℝ u x)
    (A : DifferentiableAt ℝ a x) (B : DifferentiableAt ℝ b x)
    (C : Set (E→L[ℝ]ℝ)) (cv : Convex ℝ C)
    (CA : fderiv ℝ (fun y=>t y+a y) x∈C) (CB : fderiv ℝ (fun y=>t y+b y) x∈C)
    (CU : fderiv ℝ u x∈C) :
    fderiv ℝ (fun y=>m.matchTime (t y) (u y) (a y) (b y)) x∈C := by
  have va := T.add A
  have vb := T.add B
  have vl := m.softMin_hasSameConvexDerivative U.hasFDerivAt vb.hasFDerivAt
  have cl := m.softMin_derivative_keeps_actual_convex_cone U.hasFDerivAt vb.hasFDerivAt C cv CU CB
  exact m.softMax_derivative_keeps_actual_convex_cone va.hasFDerivAt
    vl.differentiableAt.hasFDerivAt C cv CA cl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualStationarySmoothAbs.softMax_hasSameConvexDerivative
#print axioms EMClassification.Tod4.ActualStationarySmoothAbs.softMin_hasSameConvexDerivative
#print axioms EMClassification.Tod4.ActualStationarySmoothAbs.matchTime_fderiv_preserves_same_temporal_cone
