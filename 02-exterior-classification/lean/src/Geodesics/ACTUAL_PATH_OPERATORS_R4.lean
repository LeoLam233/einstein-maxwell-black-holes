import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.Equiv

open MeasureTheory
open scoped Interval

namespace EMClassification.GeodesicPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev TimeBox (T : ℝ) := Set.Icc (-T) T

local instance compactTimeBox (T : ℝ) : CompactSpace (TimeBox T) := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (TimeBox T))

noncomputable def constantPathCLM (T : ℝ) : E →L[ℝ] C(TimeBox T,E) :=
  let K : E →ₗ[ℝ] C(TimeBox T,E) :=
    { toFun := ContinuousMap.const (TimeBox T)
      map_add' := by intro u v; ext b; rfl
      map_smul' := by intro a u; ext b; rfl }
  K.mkContinuous 1 fun u => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun _ => le_rfl

noncomputable def evaluatePathCLM {T : ℝ} (t : TimeBox T) : C(TimeBox T,E) →L[ℝ] E :=
  let K : C(TimeBox T,E) →ₗ[ℝ] E :=
    { toFun := fun u => u t
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  K.mkContinuous 1 fun u => by
    change ‖u t‖ ≤ (1 : ℝ) * ‖u‖
    simpa only [one_mul] using u.norm_coe_le_norm t

def clampTime (T : ℝ) (hT : 0 ≤ T) (s : ℝ) : TimeBox T :=
  ⟨max (-T) (min T s), le_max_left _ _, max_le ((neg_nonpos.mpr hT).trans hT) (min_le_left _ _)⟩

theorem clampTime_continuous (T : ℝ) (hT : 0 ≤ T) : Continuous (clampTime T hT) := by
  apply Continuous.subtype_mk
  change Continuous (fun s : ℝ => max (-T) (min T s))
  fun_prop

theorem clampTime_eq_of_mem (T : ℝ) (hT : 0 ≤ T) (s : TimeBox T) : clampTime T hT s.val = s := by
  apply Subtype.ext
  change max (-T) (min T s.val) = s.val
  rw [min_eq_right s.property.2, max_eq_right s.property.1]

omit [CompleteSpace E] in
/-- Boundedness of the actual oriented fixed-box primitive evaluated at a
point of the real time box. The clamped extension is only of the time path,
never an extension of the spacetime metric or of the geodesic outside its
true solved tube. The exact small factor is T, not an unspecified constant. -/
theorem pathPrimitive_bound (T : ℝ) (hT : 0 ≤ T) (u : C(TimeBox T,E))
    (t : TimeBox T) : ‖∫ s in 0..t.val, u (clampTime T hT s)‖ ≤ T * ‖u‖ := by
  calc
    ‖∫ s in 0..t.val, u (clampTime T hT s)‖ ≤ |t.val - 0| * ‖u‖ :=
      by simpa only [mul_comm] using (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := t.val) (f := fun s => u (clampTime T hT s))
        (fun s _ => u.norm_coe_le_norm (clampTime T hT s)))
    _ ≤ T * ‖u‖ := by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr t.property) (norm_nonneg _)

def clampPath (T : ℝ) (hT : 0 ≤ T) (u : C(TimeBox T,E)) (s : ℝ) : E := u (clampTime T hT s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem clampPath_continuous (T : ℝ) (hT : 0 ≤ T) (u : C(TimeBox T,E)) :
    Continuous (clampPath T hT u) := u.continuous.comp (clampTime_continuous T hT)

theorem pathPrimitive_hasDerivAt (T : ℝ) (hT : 0 ≤ T) (u : C(TimeBox T,E)) (b : ℝ) :
    HasDerivAt (fun t => ∫ s in 0..t, clampPath T hT u s) (clampPath T hT u b) b := by
  have h := clampPath_continuous T hT u
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 b)
    (h.continuousOn.stronglyMeasurableAtFilter isOpen_univ b (by simp)) h.continuousAt

noncomputable def pathPrimitive (T : ℝ) (hT : 0 ≤ T) (u : C(TimeBox T,E)) : C(TimeBox T,E) where
  toFun t := ∫ s in 0..t.val, clampPath T hT u s
  continuous_toFun := (continuous_iff_continuousAt.mpr fun b =>
    (pathPrimitive_hasDerivAt T hT u b).continuousAt).comp continuous_subtype_val

noncomputable def pathPrimitiveLinear (T : ℝ) (hT : 0 ≤ T) : C(TimeBox T,E) →ₗ[ℝ] C(TimeBox T,E) where
  toFun := pathPrimitive T hT
  map_add' u v := by
    ext b
    change (∫ s in 0..b.val, clampPath T hT u s + clampPath T hT v s) =
      (∫ s in 0..b.val, clampPath T hT u s) + (∫ s in 0..b.val, clampPath T hT v s)
    exact intervalIntegral.integral_add ((clampPath_continuous T hT u).intervalIntegrable 0 b.val)
      ((clampPath_continuous T hT v).intervalIntegrable 0 b.val)
  map_smul' c u := by
    ext b
    change (∫ s in 0..b.val, c • clampPath T hT u s) = c • (∫ s in 0..b.val, clampPath T hT u s)
    exact intervalIntegral.integral_smul c _

noncomputable def pathPrimitiveCLM (T : ℝ) (hT : 0 ≤ T) : C(TimeBox T,E) →L[ℝ] C(TimeBox T,E) :=
  (pathPrimitiveLinear T hT).mkContinuous T fun u =>
    (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg u))).mpr fun b => pathPrimitive_bound T hT u b

theorem pathPrimitiveCLM_norm_le (T : ℝ) (hT : 0 ≤ T) : ‖pathPrimitiveCLM (E:=E) T hT‖ ≤ T := by
  refine ContinuousLinearMap.opNorm_le_bound _ hT fun u => ?_
  exact (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg u))).mpr fun b =>
    pathPrimitive_bound T hT u b

end EMClassification.GeodesicPath

namespace EMClassification.GeodesicPath

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiplication by the same path of actual derivative operators, in
the sup norm on the fixed compact parameter interval. -/
noncomputable def pointwiseAction (c : C(K,E →L[ℝ] F)) :
    C(K,E) →L[ℝ] C(K,F) := by
  let T : C(K,E) →ₗ[ℝ] C(K,F) :=
    { toFun := fun u => ⟨fun x => c x (u x), c.continuous.clm_apply u.continuous⟩
      map_add' := by intro u v; ext x; exact (c x).map_add (u x) (v x)
      map_smul' := by intro t u; ext x; exact (c x).map_smul t (u x) }
  refine T.mkContinuous ‖c‖ ?_
  intro u
  apply ((T u).norm_le (mul_nonneg (norm_nonneg c) (norm_nonneg u))).mpr
  intro x
  change ‖c x (u x)‖ ≤ ‖c‖*‖u‖
  exact ((c x).le_opNorm _).trans
    (mul_le_mul (c.norm_coe_le_norm x) (u.norm_coe_le_norm x) (norm_nonneg (u x)) (by exact norm_nonneg c))

theorem pointwiseAction_apply (c : C(K,E →L[ℝ] F)) (u : C(K,E)) (x : K) :
    pointwiseAction c u x = c x (u x) := rfl

theorem pointwiseAction_norm_le (c : C(K,E →L[ℝ] F)) :
    ‖pointwiseAction c‖ ≤ ‖c‖ := by
  apply (pointwiseAction c).opNorm_le_bound (norm_nonneg c)
  intro u
  apply ((pointwiseAction c u).norm_le (mul_nonneg (norm_nonneg c) (norm_nonneg u))).mpr
  intro x
  rw [pointwiseAction_apply]
  exact ((c x).le_opNorm _).trans
    (mul_le_mul (c.norm_coe_le_norm x) (u.norm_coe_le_norm x) (norm_nonneg (u x)) (by exact norm_nonneg c))

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient-to-operator map is continuous linear, so a genuine
uniform modulus for the coefficients transfers to the operator family. -/
noncomputable def pointwiseActionL :
    C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) := by
  let T : C(K,E →L[ℝ] F) →ₗ[ℝ] (C(K,E) →L[ℝ] C(K,F)) :=
    { toFun := pointwiseAction
      map_add' := by intro c d; ext u x; rfl
      map_smul' := by intro t c; ext u x; rfl }
  exact T.mkContinuous 1 (fun (c : C(K,E →L[ℝ] F)) => by
    change ‖pointwiseAction c‖ ≤ (1 : ℝ) * ‖c‖
    simpa only [one_mul] using pointwiseAction_norm_le c)

end EMClassification.GeodesicPath

namespace EMClassification.GeodesicPath

variable {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- The derivative on the same fixed time-box Banach space, by the actual
geometric-series unit of its endomorphism ring. -/
noncomputable def oneSubVolterra (A : B →L[ℝ] B) (hA : ‖A‖ < 1) : B ≃L[ℝ] B :=
  ContinuousLinearEquiv.ofUnit (Units.oneSub A hA)

theorem oneSubVolterra_apply (A : B →L[ℝ] B) (hA : ‖A‖ < 1) (u : B) :
    oneSubVolterra A hA u = u - A u := rfl

/-- Invert the real path-space IFT derivative `(z,u) ↦ (z,Bu-Kz)`,
where K is the constant-path injection and B the actual Volterra inverse
equivalence above. It preserves the original initial parameter, not merely
an unspecified isomorphism between equal Banach dimensions. -/
def preservedInitialBlock (U : B ≃L[ℝ] B) (K : P →L[ℝ] B) : (P × B) ≃L[ℝ] (P × B) := by
  let f₀ := ContinuousLinearMap.fst ℝ P B
  let f₁ := ContinuousLinearMap.snd ℝ P B
  let F := f₀.prod (U.toContinuousLinearMap.comp f₁ - K.comp f₀)
  let S := f₀.prod (U.symm.toContinuousLinearMap.comp (f₁ + K.comp f₀))
  refine ContinuousLinearEquiv.equivOfInverse F S ?_ ?_
  · intro x
    change (x.1, U.symm (U x.2 - K x.1 + K x.1)) = x
    rw [sub_add_cancel, U.symm_apply_apply]
  · intro x
    change (x.1, U (U.symm (x.2 + K x.1)) - K x.1) = x
    rw [U.apply_symm_apply, add_sub_cancel_right]

end EMClassification.GeodesicPath

#print axioms EMClassification.GeodesicPath.pathPrimitive_hasDerivAt
#print axioms EMClassification.GeodesicPath.pathPrimitiveCLM_norm_le
#print axioms EMClassification.GeodesicPath.pointwiseAction_apply
#print axioms EMClassification.GeodesicPath.pointwiseAction_norm_le
#print axioms EMClassification.GeodesicPath.pointwiseActionL
#print axioms EMClassification.GeodesicPath.oneSubVolterra_apply
#print axioms EMClassification.GeodesicPath.preservedInitialBlock
