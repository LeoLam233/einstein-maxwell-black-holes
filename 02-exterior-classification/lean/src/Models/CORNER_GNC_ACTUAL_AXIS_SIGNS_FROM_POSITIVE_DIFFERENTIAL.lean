import TOD2_CORNER_GNC_ACTUAL_FOUR_BOOST_TRUE_LINEAR_R2
import Mathlib.Analysis.Calculus.MeanValue

/-! Sign preservation of each actual normal coordinate is a direct
one-variable mean-value consequence of its true positive normal
derivative and its exact zero on the same axis. This will be applied
to both directions of the completed Exp overlap. -/
namespace EMClassification.WedgeEdge
open Set Filter Function Metric
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem gnc_actual_axis_scalar_signs_from_same_derivative
    (f df:ℝ→ℝ) (a:ℝ) (Z:f 0=0)
    (C:ContinuousOn f (Icc (min 0 a) (max 0 a)))
    (D:∀s∈Ioo (min 0 a) (max 0 a),HasDerivAt f (df s) s ∧ 0<df s) :
    (f a=0↔a=0)∧(0<f a↔0<a)∧(0≤f a↔0≤a) := by
  rcases lt_trichotomy a 0 with ca|he|ac
  · have L:min (0:ℝ) a=a := min_eq_right ca.le
    have R:max (0:ℝ) a=0 := max_eq_left ca.le
    rw [L,R] at C D
    obtain ⟨s,S,E⟩:=exists_hasDerivAt_eq_slope f df ca C (fun s h=>(D s h).1)
    have pos := (D s S).2
    rw [E,Z] at pos
    have F:f a<0 := by
      have A : 0<0-a := sub_pos.mpr ca
      have B := (div_pos_iff_of_pos_right A).mp pos
      linarith only [B]
    exact ⟨iff_of_false F.ne ca.ne,iff_of_false (not_lt_of_ge F.le) (not_lt_of_ge ca.le),
      iff_of_false (not_le_of_gt F) (not_le_of_gt ca)⟩
  · subst a
    simp [Z]
  · have L:min (0:ℝ) a=0 := min_eq_left ac.le
    have R:max (0:ℝ) a=a := max_eq_right ac.le
    rw [L,R] at C D
    obtain ⟨s,S,E⟩:=exists_hasDerivAt_eq_slope f df ac C (fun s h=>(D s h).1)
    have pos := (D s S).2
    rw [E,Z,sub_zero,sub_zero] at pos
    have F : 0<f a := (div_pos_iff_of_pos_right ac).mp pos
    exact ⟨iff_of_false F.ne' ac.ne',iff_of_true F ac,iff_of_true F.le ac.le⟩

theorem gnc_actual_chart_keeps_normal_axis_sign_on_one_true_line
    (Φ:SpaceTimeModel→SpaceTimeModel) (O:Set SpaceTimeModel) (openO:IsOpen O)
    (h:ContDiffOn ℝ 1 Φ O) (z:SpaceTimeModel) (i:Ix4) (a:ℝ)
    (Z:axisRead i (Φ z)=0)
    (room:∀s∈Icc (min 0 a) (max 0 a),z+s • eAxis i∈O)
    (cost:∀s∈Ioo (min 0 a) (max 0 a),0<axisRead i (fderiv ℝ Φ (z+s • eAxis i) (eAxis i))) :
    let y:=axisRead i (Φ (z+a • eAxis i))
    (y=0↔a=0)∧(0<y↔0<a)∧(0≤y↔0≤a) := by
  let c:=fun s:ℝ=>z+s • eAxis i
  let f:=fun s=>axisRead i (Φ (c s))
  let df:=fun s=>axisRead i (fderiv ℝ Φ (c s) (eAxis i))
  have c0 : f 0=0 := by simpa only [f,c,zero_smul,add_zero] using Z
  have dc (s:ℝ) : HasDerivAt c (eAxis i) s := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id s).smul_const (eAxis i)).const_add z)
  have hder (s:ℝ) (S:s∈Icc (min 0 a) (max 0 a)) : HasDerivAt f (df s) s := by
    have B := ((h (c s) (room s S)).contDiffAt (openO.mem_nhds (room s S))).differentiableAt (by decide)
    exact (axisRead i).hasFDerivAt.comp_hasDerivAt s (B.hasFDerivAt.comp_hasDerivAt s (dc s))
  have F : ContinuousOn f (Icc (min 0 a) (max 0 a)) :=
    fun s S=>(hder s S).continuousAt.continuousWithinAt
  exact gnc_actual_axis_scalar_signs_from_same_derivative f df a c0 F
    (fun s S=>⟨hder s ⟨S.1.le,S.2.le⟩,cost s S⟩)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_axis_scalar_signs_from_same_derivative
#print axioms EMClassification.WedgeEdge.gnc_actual_chart_keeps_normal_axis_sign_on_one_true_line
