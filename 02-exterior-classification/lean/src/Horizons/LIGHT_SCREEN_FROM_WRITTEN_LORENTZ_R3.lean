import DOC_FAR_POLYGON_GEOMETRY_R2
import GEODESIC_ACTUAL_RICCI_SCREEN_R2
import NULL_AREA_REGULAR_PHYSICAL_COVECTOR_R2
import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2

open Set Filter Function
open scoped Topology BigOperators RealInnerProductSpace
namespace EMClassification
noncomputable section

theorem horizon_lightScreen_from_written_Lorentz_frame
    (B : ChartBilinear) (E : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hB : ∀ u v, B u v = -((E u) 0*(E v) 0)+
      ∑ i : Fin 3, (E u) i.succ*(E v) i.succ) (k : SpaceTimeModel) :
    ∃ X Y, LightScreen B k X Y := by
  let m := nullAreaGraphProjection (E k)
  obtain ⟨U,hU,hKU,_⟩ := farChart_two_vectors_orthogonal_axis m m
  obtain ⟨V,hV,hKV,hUV⟩ := farChart_two_vectors_orthogonal_axis m U
  let J := fluxBoxFrame 1 (by norm_num)
  let X := E.symm (J (0,U))
  let Y := E.symm (J (0,V))
  have hEX : E X = J (0,U) := E.apply_symm_apply _
  have hEY : E Y = J (0,V) := E.apply_symm_apply _
  have hSX : ∀ i : Fin 3, (E X) i.succ = U i := by
    intro i; rw [hEX]; rfl
  have hSY : ∀ i : Fin 3, (E Y) i.succ = V i := by
    intro i; rw [hEY]; rfl
  have hX₀ : (E X) 0 = 0 := by rw [hEX]; exact (nullArea_fluxBoxFrame_one_coords (0:ℝ) U).1
  have hY₀ : (E Y) 0 = 0 := by rw [hEY]; exact (nullArea_fluxBoxFrame_one_coords (0:ℝ) V).1
  have hM (i : Fin 3) : (E k) i.succ = m i := (nullAreaGraphProjection_apply (E k) i).symm
  have hInner (x y : SpaceModel) : inner ℝ x y = ∑ i : Fin 3, x i*y i := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply,conj_trivial,mul_comm]
  refine ⟨X,Y,⟨?_,?_,?_,?_,?_⟩⟩
  · simp only [hB,hX₀,mul_zero,neg_zero,zero_add,hM,hSX,← hInner,hKU]
  · simp only [hB,hY₀,mul_zero,neg_zero,zero_add,hM,hSY,← hInner,hKV]
  · simp only [hB,hX₀,mul_zero,neg_zero,zero_add,hSX,← hInner,real_inner_self_eq_norm_sq,hU,one_pow]
  · simp only [hB,hY₀,mul_zero,neg_zero,zero_add,hSY,← hInner,real_inner_self_eq_norm_sq,hV,one_pow]
  · simp only [hB,hX₀,hY₀,mul_zero,neg_zero,zero_add,hSX,hSY,← hInner,hUV]

end
end EMClassification
#print axioms EMClassification.horizon_lightScreen_from_written_Lorentz_frame
