import TOD2_ANY_END_KID_ACTUAL_FAR_REGION_PRECONNECTED_R3

/-! Both types of components of the complement of a compact core in the
original Cartesian punctured cut are genuinely connected. In particular
a small punctured ball is not replaced by a cylinder with a missing pole. -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem actual_punctured_Cartesian_ball_is_preconnected (c:SpaceModel) (d:ℝ) :
    IsPreconnected {x:SpaceModel | 0 < dist x c ∧ dist x c < d} := by
  have rk : 1 < Module.rank ℝ SpaceModel := by
    rw [←Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  let S := sphere (0:SpaceModel) 1
  let f := fun p:ℝ×SpaceModel => c + p.1 • p.2
  have F : Continuous f := continuous_const.add (continuous_fst.smul continuous_snd)
  have C : IsPreconnected ((Ioo 0 d).prod S) :=
    isPreconnected_Ioo.prod (isPreconnected_sphere rk 0 1)
  have D (u:SpaceModel) : dist (c+u) c = ‖u‖ := by
    rw [dist_eq_norm]
    congr 1
    abel
  have E : f '' ((Ioo 0 d).prod S) = {x:SpaceModel | 0 < dist x c ∧ dist x c < d} := by
    ext x
    constructor
    · rintro ⟨⟨a,u⟩,⟨⟨ha,hb⟩,hu⟩,rfl⟩
      have U : ‖u‖=1 := by
        have H : dist u (0:SpaceModel)=1 := hu
        simpa only [dist_zero_right] using H
      have ha0 : 0<a := ha
      change 0 < dist (c+a • u) c ∧ dist (c+a • u) c < d
      rw [D,norm_smul,Real.norm_eq_abs,abs_of_pos ha0,U,mul_one]
      exact ⟨ha,hb⟩
    · intro h
      change 0 < dist x c ∧ dist x c < d at h
      let a := dist x c
      have h0 : 0<a := h.1
      refine ⟨(a,a⁻¹ • (x-c)),⟨h,?_⟩,?_⟩
      · change dist (a⁻¹ • (x-c)) (0:SpaceModel)=1
        have ha : ‖x-c‖=a := (dist_eq_norm x c).symm
        rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h0),
          ha,inv_mul_cancel₀ h0.ne']
      · change c + a • (a⁻¹ • (x-c)) = x
        rw [smul_smul,mul_inv_cancel₀ h0.ne',one_smul]
        abel
  rw [←E]
  exact C.image f F.continuousOn

theorem actual_punctured_Cartesian_ball_nonempty (c:SpaceModel) (d:ℝ) (hd:0<d) :
    ({x:SpaceModel | 0 < dist x c ∧ dist x c < d}:Set SpaceModel).Nonempty := by
  let x := c + (d/2) • EuclideanSpace.single (0:Fin 3) (1:ℝ)
  have e : dist x c = d/2 := by
    have e' : x-c = (d/2) • EuclideanSpace.single (0:Fin 3) (1:ℝ) := by
      dsimp [x]
      abel
    rw [dist_eq_norm,e',norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have h : ‖EuclideanSpace.single (0:Fin 3) (1:ℝ)‖=1 := by
      simp only [PiLp.norm_single,Real.norm_eq_abs,abs_one]
    rw [h,mul_one]
  refine ⟨x,?_⟩
  change 0<dist x c ∧ dist x c<d
  rw [e]
  constructor <;> linarith

end
end EMClassification
#print axioms EMClassification.actual_punctured_Cartesian_ball_is_preconnected
#print axioms EMClassification.actual_punctured_Cartesian_ball_nonempty
