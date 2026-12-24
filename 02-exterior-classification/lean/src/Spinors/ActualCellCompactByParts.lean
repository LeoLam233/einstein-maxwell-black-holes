import integration_tod3.SpinActualPeriodicByParts
import integration_tod3.SpinActualPeriodicHMinusOneRead

/-! From the same cell FTC, interior compact test functions need
zero face traces, not global periodization. This is the direct read
from the periodic auxiliary solution back to the local weak PDE. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

theorem actual_cell_axis_derivative_integral_faces
    (T : ℝ) (hT : 0<T) (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f)
    (faces : (∀ y z,f ((T,y),z)=f ((0,y),z)) ∧
      (∀ x z,f ((x,T),z)=f ((x,0),z)) ∧
      (∀ x y,f ((x,y),T)=f ((x,y),0))) (i : Fin 3) :
    (∫ x,chartDirectional (cubeCoordinate i) f x ∂actualCubePeriodMeasure T)=0 := by
  let μ := intervalPeriodMeasure T
  let d (i : Fin 3) := chartDirectional (cubeCoordinate i) f
  have C (i : Fin 3) : Continuous (d i) := (smooth_chartDirectional hf _).continuous
  have I (i : Fin 3) : Integrable (d i) ((μ.prod μ).prod μ) := by
    rw [←actual_periodCell_measure_prod T]
    exact continuous_actual_periodCell_integrable T (d i) (C i)
  have dx (y z : ℝ) : (∫ t,d 0 ((t,y),z) ∂μ)=0 := by
    apply actual_periodic_interval_derivative_integral T hT (fun t=>f ((t,y),z))
    · exact (C 0).comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    · intro x
      simpa [d,cubeCoordinate,cubeDirectionX,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
        actual_cube_lineDeriv f (hf.differentiable (by simp)) ((0,y),z) cubeDirectionX x
    · exact faces.1 y z
  have dy (x z : ℝ) : (∫ t,d 1 ((x,t),z) ∂μ)=0 := by
    apply actual_periodic_interval_derivative_integral T hT (fun t=>f ((x,t),z))
    · exact (C 1).comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    · intro y
      simpa [d,cubeCoordinate,cubeDirectionY,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
        actual_cube_lineDeriv f (hf.differentiable (by simp)) ((x,0),z) cubeDirectionY y
    · exact faces.2.1 x z
  have dz (x y : ℝ) : (∫ t,d 2 ((x,y),t) ∂μ)=0 := by
    apply actual_periodic_interval_derivative_integral T hT (fun t=>f ((x,y),t))
    · exact (C 2).comp (continuous_const.prodMk continuous_id)
    · intro z
      simpa [d,cubeCoordinate,cubeDirectionZ,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
        actual_cube_lineDeriv f (hf.differentiable (by simp)) ((x,y),0) cubeDirectionZ z
    · exact faces.2.2 x y
  change (∫ x,d i x ∂actualCubePeriodMeasure T)=0
  rw [actual_periodCell_measure_prod T]
  fin_cases i
  · change (∫ x,d 0 x ∂(μ.prod μ).prod μ)=0
    rw [integral_prod_symm _ (I 0)]
    have V (z : ℝ) : (∫ y : ℝ×ℝ,d 0 (y,z) ∂μ.prod μ)=0 := by
      rw [integral_prod_symm (fun y : ℝ×ℝ=>d 0 (y,z)) (continuous_actual_periodFace_integrable T _ 
        ((C 0).comp (continuous_id.prodMk continuous_const)))]
      change (∫ y,∫ t,d 0 ((t,y),z) ∂μ ∂μ)=0
      simp_rw [dx]
      exact integral_zero _ _
    simp_rw [V]
    exact integral_zero _ _
  · change (∫ x,d 1 x ∂(μ.prod μ).prod μ)=0
    rw [integral_prod_symm _ (I 1)]
    have V (z : ℝ) : (∫ y : ℝ×ℝ,d 1 (y,z) ∂μ.prod μ)=0 := by
      rw [integral_prod (fun y : ℝ×ℝ=>d 1 (y,z)) (continuous_actual_periodFace_integrable T _
        ((C 1).comp (continuous_id.prodMk continuous_const)))]
      change (∫ x,∫ t,d 1 ((x,t),z) ∂μ ∂μ)=0
      simp_rw [dy]
      exact integral_zero _ _
    simp_rw [V]
    exact integral_zero _ _
  · change (∫ x,d 2 x ∂(μ.prod μ).prod μ)=0
    rw [integral_prod _ (I 2)]
    have V (y : ℝ×ℝ) : (∫ t,d 2 (y,t) ∂μ)=0 := dz y.1 y.2
    simp_rw [V]
    exact integral_zero _ _

def actualOpenUnitCube : Opens CubePoint :=
  ⟨(Ioo (0:ℝ) 1 ×ˢ Ioo 0 1) ×ˢ Ioo 0 1,(isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo⟩

theorem actualOpenUnitCube_in_cell : (actualOpenUnitCube : Set CubePoint)⊆cubeCell 0 0 0 1 := by
  intro x hx
  change x∈(Ioc (0:ℝ) (0+1) ×ˢ Ioc 0 (0+1)) ×ˢ Ioc 0 (0+1)
  simp only [zero_add]
  exact ⟨⟨Ioo_subset_Ioc_self hx.1.1,Ioo_subset_Ioc_self hx.1.2⟩,Ioo_subset_Ioc_self hx.2⟩

theorem actual_unit_cube_no_face_trace (p : CubePoint→ℝ) (S : support p⊆actualOpenUnitCube) :
    (∀ y z,p ((1,y),z)=0 ∧ p ((0,y),z)=0) ∧
      (∀ x z,p ((x,1),z)=0 ∧ p ((x,0),z)=0) ∧
      (∀ x y,p ((x,y),1)=0 ∧ p ((x,y),0)=0) := by
  have E (x : CubePoint) (h : x∉actualOpenUnitCube) : p x=0 := by
    by_contra q
    exact h (S q)
  refine ⟨fun y z=>⟨E _ ?_,E _ ?_⟩,fun x z=>⟨E _ ?_,E _ ?_⟩,fun x y=>⟨E _ ?_,E _ ?_⟩⟩ <;>
    intro h
  · exact (lt_irrefl (1:ℝ)) h.1.1.2
  · exact (lt_irrefl (0:ℝ)) h.1.1.1
  · exact (lt_irrefl (1:ℝ)) h.1.2.2
  · exact (lt_irrefl (0:ℝ)) h.1.2.1
  · exact (lt_irrefl (1:ℝ)) h.2.2
  · exact (lt_irrefl (0:ℝ)) h.2.1

theorem actual_unitCube_local_byParts (q p : CubePoint→ℝ)
    (hq : ContDiff ℝ ∞ q) (hp : ContDiff ℝ ∞ p) (S : support p⊆actualOpenUnitCube) (i : Fin 3) :
    (∫ x,chartDirectional (cubeCoordinate i) q x*p x ∂actualCubePeriodMeasure 1)=
      -(∫ x,q x*chartDirectional (cubeCoordinate i) p x ∂actualCubePeriodMeasure 1) := by
  obtain ⟨X,Y,Z⟩ := actual_unit_cube_no_face_trace p S
  have W := actual_cell_axis_derivative_integral_faces 1 one_pos (fun x=>q x*p x) (hq.mul hp)
    ⟨fun y z=>by rw [(X y z).1,(X y z).2,mul_zero,mul_zero],
      fun x z=>by rw [(Y x z).1,(Y x z).2,mul_zero,mul_zero],
      fun x y=>by rw [(Z x y).1,(Z x y).2,mul_zero,mul_zero]⟩ i
  simp_rw [writtenCubeDirectional_mul q p hq hp i] at W
  have E := integral_add
    (continuous_actual_periodCell_integrable 1 (fun x=>chartDirectional (cubeCoordinate i) q x*p x)
      ((smooth_chartDirectional hq _).continuous.mul hp.continuous))
    (continuous_actual_periodCell_integrable 1 (fun x=>q x*chartDirectional (cubeCoordinate i) p x)
      (hq.continuous.mul (smooth_chartDirectional hp _).continuous))
  have R := E.symm.trans W
  linarith only [R]

#print axioms actual_cell_axis_derivative_integral_faces
#print axioms actualOpenUnitCube_in_cell
#print axioms actual_unitCube_local_byParts
end
end EMClassification.Tod3.SpinWeak
