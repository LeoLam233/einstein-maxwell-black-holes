import TOD2_REALIZATION_MP_ACTUAL_HARMONIC_FIRST_R2
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-! The actual second spatial derivatives of the finite-centre
MP potential have zero Euclidean trace away from the named centres. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2200000

def mpPhysicalAxis (i : Fin 3) : Spatial := Pi.single i (1:ℝ)

theorem norm_MP_physical_axis_component (x : Spatial) (i : Fin 3) :
    spatialDot x (mpPhysicalAxis i)=x i := by
  unfold spatialDot mpPhysicalAxis
  simp [Pi.single_apply,mul_ite]

def mpActualCoulombGradient (m : ℝ) (c x : Spatial) (i : Fin 3) : ℝ :=
  -(m*(x i-c i)/(mpActualAmbientRadius c x)^3)

def mpActualCoulombDiagonal (m : ℝ) (c x : Spatial) (i : Fin 3) : ℝ :=
  m*(3*(x i-c i)^2-(mpActualAmbientRadius c x)^2)/(mpActualAmbientRadius c x)^5

theorem norm_MP_true_axis_gradient_line_derivative
    (m : ℝ) (c x : Spatial) (i : Fin 3) (away : x≠c) :
    HasDerivAt (fun t:ℝ=>mpActualCoulombGradient m c (x+t • mpPhysicalAxis i) i)
      (mpActualCoulombDiagonal m c x i) 0 := by
  let R := mpActualAmbientRadius c x
  have R0 : R≠0 := (Real.sqrt_pos.mpr (norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr away))).ne'
  have hbase : mpActualAmbientRadius c (x+(0:ℝ) • mpPhysicalAxis i)=R := by simp [R]
  have u : HasDerivAt (fun t:ℝ=>x i+t-c i) 1 0 :=
    (((hasDerivAt_id (0:ℝ)).const_add (x i)).sub_const (c i))
  have ud : HasDerivAt (fun t:ℝ=>m*((x+t • mpPhysicalAxis i) i-c i)) (m*1) 0 := by
    convert u.const_mul m using 1
    funext t
    simp [mpPhysicalAxis]
  have rd := norm_MP_ambient_radius_scalar_line_derivative c x (mpPhysicalAxis i) away
  rw [norm_MP_physical_axis_component] at rd
  have R₁ : (fun t:ℝ=>mpActualAmbientRadius c (x+t • mpPhysicalAxis i)) 0 ≠ 0 := by
    change mpActualAmbientRadius c (x+(0:ℝ) • mpPhysicalAxis i)≠0
    exact hbase.symm ▸ R0
  have P := (ud.div (rd.pow 3) (pow_ne_zero _ R₁)).neg
  apply P.congr_deriv
  simp only [Pi.pow_apply,Pi.sub_apply,zero_smul,add_zero]
  unfold mpActualCoulombDiagonal
  rw [←show R=mpActualAmbientRadius c x from rfl]
  norm_num
  field_simp [R0]
  ring

theorem norm_MP_actual_single_coulomb_trace
    (m : ℝ) (c x : Spatial) (away : x≠c) :
    (∑i:Fin 3,mpActualCoulombDiagonal m c x i)=0 := by
  let r := mpActualAmbientRadius c x
  have a : (∑i:Fin 3,(x i-c i)^2)=r^2 := by
    have t : 0≤spatialDot (x-c) (x-c) :=
      (norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr away)).le
    change _=(Real.sqrt (spatialDot (x-c) (x-c)))^2
    rw [Real.sq_sqrt t]
    unfold spatialDot
    apply Finset.sum_congr rfl
    intro i _
    simp [pow_two]
  change (∑i:Fin 3,m*(3*(x i-c i)^2-r^2)/r^5)=0
  simp_rw [←div_mul_eq_mul_div,←Finset.mul_sum,Finset.sum_sub_distrib]
  rw [←Finset.mul_sum,a]
  simp

namespace MPCenters
variable {k : ℕ}

def actualMPAmbientAxisGradient (P : MPCenters k) (x : Spatial) (i : Fin 3) : ℝ :=
  ∑c:Fin k,mpActualCoulombGradient (P.mass c) (P.center c) x i

theorem actualMPAmbientAxisGradient_reads_true_first (P : MPCenters k)
    (x : P.Exterior) (i : Fin 3) :
    HasDerivAt (fun t:ℝ=>P.actualMPAmbientH (x.val+t • mpPhysicalAxis i))
      (P.actualMPAmbientAxisGradient x.val i) 0 := by
  apply (P.actualMPAmbientH_true_line_first x (mpPhysicalAxis i)).congr_deriv
  unfold actualMPAmbientAxisGradient dH mpActualCoulombGradient
  simp_rw [norm_MP_physical_axis_component,←Finset.sum_neg_distrib,Pi.sub_apply,mpActualAmbientRadius]

theorem actualMPAmbientH_true_Laplacian_zero (P : MPCenters k) (x : P.Exterior) :
    ∃D:Fin 3→ℝ,(∀i:Fin 3,
        HasDerivAt (fun t:ℝ=>P.actualMPAmbientAxisGradient (x.val+t • mpPhysicalAxis i) i)
          (D i) 0) ∧ (∑i:Fin 3,D i)=0 := by
  refine ⟨fun i=>∑c:Fin k,mpActualCoulombDiagonal (P.mass c) (P.center c) x.val i, ?_,?_⟩
  · intro i
    exact HasDerivAt.fun_sum (fun c _=>norm_MP_true_axis_gradient_line_derivative
      (P.mass c) (P.center c) x.val i (x.property c))
  · rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun c _=>norm_MP_actual_single_coulomb_trace
      (P.mass c) (P.center c) x.val (x.property c))

end MPCenters
end
end EMClassification
#print axioms EMClassification.MPCenters.actualMPAmbientAxisGradient_reads_true_first
#print axioms EMClassification.MPCenters.actualMPAmbientH_true_Laplacian_zero
