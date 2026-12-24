import TOD4_GRAPH_FACE_ACTUAL_DIAGONAL_AXIS_JETS_R2

/-! C30R L2900–2910: one positive return dilation at the
same physical bifurcate axis fixes only zero total boost weight.
The weighted tensor Taylor jets are therefore all even for the
simultaneous two-normal sign change, including mixed tensor slots. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFaceBoostExponent (i : Ix4) : ℤ := if i=0 then 1 else if i=1 then -1 else 0

def actualFaceBoostScalar (scale : ℝ) (i : Ix4) : ℝ := scale ^ actualFaceBoostExponent i

theorem actualFace_reflection_scalar_is_boost_exponent (i : Ix4) :
    actualGraphFaceMetricSign i=actualFaceBoostScalar (-1) i := by
  fin_cases i
  · change (-1:ℝ)=(-1:ℝ)^(1:ℤ)
    norm_num
  · change (-1:ℝ)=(-1:ℝ)^(-1:ℤ)
    norm_num
  · change (1:ℝ)=(-1:ℝ)^(0:ℤ)
    norm_num
  · change (1:ℝ)=(-1:ℝ)^(0:ℤ)
    norm_num

theorem actualFace_boost_true_word_weight (scale : ℝ) (hscale : scale≠0) (I : List Ix4) :
    (I.map (actualFaceBoostScalar scale)).prod=scale ^ (I.map actualFaceBoostExponent).sum := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,actualFaceBoostScalar,zpow_add₀ hscale]

theorem actualFace_boost_invariant_coefficient_even
    (scale a : ℝ) (hscale : 1<scale) (I : List Ix4)
    (h : a=(I.map (actualFaceBoostScalar scale)).prod*a) :
    a=(I.map actualGraphFaceMetricSign).prod*a := by
  by_cases ha : a=0
  · rw [ha,mul_zero]
  have hscale₀ : scale≠0 := by positivity
  have hprod : (I.map (actualFaceBoostScalar scale)).prod=1 := by
    apply mul_right_cancel₀ ha
    rw [one_mul,←h]
  rw [actualFace_boost_true_word_weight scale hscale₀] at hprod
  have E := congrArg Real.log hprod
  rw [Real.log_zpow,Real.log_one] at E
  have l : Real.log scale≠0 := (Real.log_pos hscale).ne'
  have Z : (I.map actualFaceBoostExponent).sum=0 := by
    exact_mod_cast (mul_eq_zero.mp E).resolve_right l
  rw [show actualGraphFaceMetricSign=actualFaceBoostScalar (-1) from
    funext actualFace_reflection_scalar_is_boost_exponent,
    actualFace_boost_true_word_weight (-1) (by norm_num : (-1:ℝ)≠0),Z,zpow_zero,one_mul]

set_option maxHeartbeats 900000 in
theorem actualFace_same_metric_boost_produces_reflection_Taylor
    (axis : Ix4→SpaceTimeModel) (scale : ℝ) (hscale : 1<scale)
    (A J : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (a : ∀ i,A (axis i)=actualFaceBoostScalar scale i • axis i)
    (j : ∀ i,J (axis i)=actualGraphFaceMetricSign i • axis i)
    (O : Opens SpaceTimeModel) (p : SpaceTimeModel) (pO : p∈O)
    (Ap : A p=p) (Jp : J p=p)
    (G : Cov2) (hG : ∀ i k,ContDiffOn ℝ ∞ (fun x=>G x i k) O)
    (inv : ∀ i k,(fun x=>G x i k)=ᶠ[𝓝 p]
      (fun x=>actualFaceBoostScalar scale i*actualFaceBoostScalar scale k*G (A x) i k)) :
    ∀ i k (I : List Ix4),
      actualFaceAxisWord axis I (fun x=>G x i k) p =
      actualFaceAxisWord axis I (fun x=>actualGraphFaceMetricSign i*actualGraphFaceMetricSign k*G (J x) i k) p := by
  intro i k I
  let c := actualFaceAxisWord axis I (fun x=>G x i k) p
  have b := actualFace_axisWord_from_diagonal_germ axis I (fun x=>G x i k)
    (actualFaceBoostScalar scale i*actualFaceBoostScalar scale k) A (actualFaceBoostScalar scale) a O (hG i k) p pO Ap (inv i k)
  have b' : c=((i::k::I).map (actualFaceBoostScalar scale)).prod*c := by
    simpa only [List.map_cons,List.prod_cons,mul_assoc,c] using b
  have s := actualFace_boost_invariant_coefficient_even scale c hscale (i::k::I) b'
  have P : J p∈O := by rwa [Jp]
  have Jread := actualFace_axisWord_scaling_diagonal axis I (fun x=>G x i k)
    (actualGraphFaceMetricSign i*actualGraphFaceMetricSign k) J actualGraphFaceMetricSign j O (hG i k) P
  have Jr : actualFaceAxisWord axis I (fun x=>actualGraphFaceMetricSign i*actualGraphFaceMetricSign k*G (J x) i k) p =
      (actualGraphFaceMetricSign i*actualGraphFaceMetricSign k)*(I.map actualGraphFaceMetricSign).prod*c :=
    Jread.trans (congrArg (fun y=>(actualGraphFaceMetricSign i*actualGraphFaceMetricSign k)*
      (I.map actualGraphFaceMetricSign).prod*actualFaceAxisWord axis I (fun x=>G x i k) y) Jp)
  rw [Jr]
  simpa only [List.map_cons,List.prod_cons,mul_assoc,c] using s

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_boost_true_word_weight
#print axioms EMClassification.Tod4.actualFace_boost_invariant_coefficient_even
#print axioms EMClassification.Tod4.actualFace_same_metric_boost_produces_reflection_Taylor
