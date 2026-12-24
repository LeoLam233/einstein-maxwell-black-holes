import TOD2_REALIZATION_MP_ACTUAL_MAXWELL_DENSITY_R3
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Derive the exact full log H Hessian of the one finite
physical MP potential, including its off-diagonal entries
and log-harmonic trace. These are not prescribed jets. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators
noncomputable section
set_option maxRecDepth 4450
set_option maxHeartbeats 3100000

def mpActualCoulombHessian (m:ℝ) (c x:Spatial) (i j:Fin 3) : ℝ :=
  m*(3*(x i-c i)*(x j-c j)-(if i=j then 1 else 0)*(mpActualAmbientRadius c x)^2)/
    (mpActualAmbientRadius c x)^5

theorem norm_MP_actual_Coulomb_axis_hessian
    (m:ℝ) (c x:Spatial) (i j:Fin 3) (away:x≠c) :
    HasDerivAt (fun t:ℝ=>mpActualCoulombGradient m c (x+t • mpPhysicalAxis i) j)
      (mpActualCoulombHessian m c x i j) 0 := by
  let R := mpActualAmbientRadius c x
  let ε : ℝ := if i=j then 1 else 0
  have R0 : R≠0 := (Real.sqrt_pos.mpr (norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr away))).ne'
  have hbase : mpActualAmbientRadius c (x+(0:ℝ) • mpPhysicalAxis i)=R := by simp [R]
  have u : HasDerivAt (fun t:ℝ=>x j+t*ε-c j) ε 0 := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const ε).const_add (x j)).sub_const (c j)
  have ud : HasDerivAt (fun t:ℝ=>m*((x+t • mpPhysicalAxis i) j-c j)) (m*ε) 0 := by
    have g : (fun t:ℝ=>m*((x+t • mpPhysicalAxis i) j-c j))=
        (fun t:ℝ=>m*(x j+t*ε-c j)) := by
      funext t
      by_cases h:i=j
      · subst j
        simp [mpPhysicalAxis,ε]
      · have h' : j≠i := Ne.symm h
        simp [mpPhysicalAxis,ε,h,h']
    rw [g]
    exact u.const_mul m
  have rd := norm_MP_ambient_radius_scalar_line_derivative c x (mpPhysicalAxis i) away
  rw [norm_MP_physical_axis_component] at rd
  have R₁ : (fun t:ℝ=>mpActualAmbientRadius c (x+t • mpPhysicalAxis i)) 0≠0 := by
    change mpActualAmbientRadius c (x+(0:ℝ) • mpPhysicalAxis i)≠0
    rw [hbase]
    exact R0
  have P := (ud.div (rd.pow 3) (pow_ne_zero _ R₁)).neg
  apply P.congr_deriv
  simp only [Pi.pow_apply,Pi.sub_apply,zero_smul,add_zero]
  unfold mpActualCoulombHessian
  change -((m*ε*R^3-m*(x j-c j)*(3*R^(3-1)*((x i-c i)/R)))/(R^3)^2)=_
  rw [←show R=mpActualAmbientRadius c x from rfl]
  change _=m*(3*(x i-c i)*(x j-c j)-ε*R^2)/R^5
  norm_num
  field_simp [R0]
  ring

namespace MPCenters
variable {k:ℕ}

def actualMPAmbientHessian (P:MPCenters k) (x:Spatial) : Fin 3→Fin 3→ℝ :=
  fun i j=>∑c:Fin k,mpActualCoulombHessian (P.mass c) (P.center c) x i j

def actualMPAmbientLogGradient (P:MPCenters k) (x:Spatial) (i:Fin 3) : ℝ :=
  P.actualMPAmbientAxisGradient x i/P.actualMPAmbientH x

def actualMPAmbientLogHessian (P:MPCenters k) (x:Spatial) (i j:Fin 3) : ℝ :=
  P.actualMPAmbientHessian x i j/P.actualMPAmbientH x-
    P.actualMPAmbientLogGradient x i*P.actualMPAmbientLogGradient x j

theorem actualMP_true_log_first_second_and_harmonic (P:MPCenters k) (x:P.Exterior) :
    (∀i:Fin 3,HasDerivAt (fun t:ℝ=>Real.log (P.actualMPAmbientH (x.val+t • mpPhysicalAxis i)))
      (P.actualMPAmbientLogGradient x.val i) 0) ∧
    (∀i j:Fin 3,HasDerivAt (fun t:ℝ=>P.actualMPAmbientLogGradient (x.val+t • mpPhysicalAxis i) j)
      (P.actualMPAmbientLogHessian x.val i j) 0) ∧
    (∀i j,P.actualMPAmbientLogHessian x.val i j=P.actualMPAmbientLogHessian x.val j i) ∧
    (∑i:Fin 3,P.actualMPAmbientLogHessian x.val i i)+
      (∑i:Fin 3,(P.actualMPAmbientLogGradient x.val i)^2)=0 := by
  let H := P.actualMPAmbientH x.val
  have h0 : 0<H := P.actualMPAmbientH_pos x.val
  have at0 (i:Fin 3) : P.actualMPAmbientH (x.val+(0:ℝ) • mpPhysicalAxis i)=H := by simp [H]
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have D := P.actualMPAmbientAxisGradient_reads_true_first x i
    have r := (Real.hasDerivAt_log ((at0 i).trans_ne h0.ne')).comp 0 D
    apply r.congr_deriv
    simp [actualMPAmbientLogGradient,div_eq_mul_inv,mul_comm]
  · intro i j
    have hg : HasDerivAt (fun t:ℝ=>P.actualMPAmbientAxisGradient (x.val+t • mpPhysicalAxis i) j)
        (P.actualMPAmbientHessian x.val i j) 0 :=
      HasDerivAt.fun_sum (fun c _=>norm_MP_actual_Coulomb_axis_hessian
        (P.mass c) (P.center c) x.val i j (x.property c))
    have hd := (hg.div (P.actualMPAmbientAxisGradient_reads_true_first x i) ((at0 i).trans_ne h0.ne'))
    apply hd.congr_deriv
    unfold actualMPAmbientLogHessian actualMPAmbientLogGradient
    simp only [zero_smul,add_zero]
    change _=P.actualMPAmbientHessian x.val i j/H-
      P.actualMPAmbientAxisGradient x.val i/H*(P.actualMPAmbientAxisGradient x.val j/H)
    have hH : P.actualMPAmbientH x.val≠0 := h0.ne'
    dsimp [H]
    field_simp [hH]
  · intro i j
    have e : P.actualMPAmbientHessian x.val i j=P.actualMPAmbientHessian x.val j i := by
      unfold actualMPAmbientHessian
      apply Finset.sum_congr rfl
      intro a _
      unfold mpActualCoulombHessian
      rw [show (if i=j then (1:ℝ) else 0)=(if j=i then 1 else 0) by simp [eq_comm]]
      ring
    simp only [actualMPAmbientLogHessian,e]
    ring
  · have E : (∑i:Fin 3,P.actualMPAmbientHessian x.val i i)=0 := by
      rcases P.actualMPAmbientH_true_Laplacian_zero x with ⟨d,ld,sd⟩
      have exactD (i:Fin 3) :
          P.actualMPAmbientHessian x.val i i=d i := by
        have A : HasDerivAt (fun t:ℝ=>P.actualMPAmbientAxisGradient (x.val+t • mpPhysicalAxis i) i)
            (P.actualMPAmbientHessian x.val i i) 0 :=
          HasDerivAt.fun_sum (fun c _=>norm_MP_actual_Coulomb_axis_hessian
            (P.mass c) (P.center c) x.val i i (x.property c))
        exact A.unique (ld i)
      simpa only [exactD] using sd
    unfold actualMPAmbientLogHessian
    simp_rw [←sq,Finset.sum_sub_distrib,←Finset.sum_div,E,zero_div,zero_sub,neg_add_cancel]

end MPCenters
end
end EMClassification
#print axioms EMClassification.norm_MP_actual_Coulomb_axis_hessian
#print axioms EMClassification.MPCenters.actualMP_true_log_first_second_and_harmonic
