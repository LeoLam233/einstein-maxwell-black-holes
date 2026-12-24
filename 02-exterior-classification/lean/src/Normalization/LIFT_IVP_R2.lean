import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import Mathlib.Tactic.Linarith

/-! Nonlinear version of the existing true parameter-IVP tool.
It requires only an integrated vertical Lipschitz coefficient,
which is exactly the small quantity in C30R L426–441 even for
arbitrarily large transverse endpoints. No uniform sup in radius. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace RadialLiftIVP
abbrev Time := ParallelIVP.Time

def integrand (F : C(Time×ℝ,ℝ)) (y : C(Time,ℝ)) (s : ℝ) : ℝ :=
  F (ParallelIVP.clamp s,y (ParallelIVP.clamp s))

theorem integrand_continuous (F : C(Time×ℝ,ℝ)) (y : C(Time,ℝ)) :
    Continuous (integrand F y) :=
  F.continuous.comp (ParallelIVP.clamp_continuous.prodMk (y.continuous.comp ParallelIVP.clamp_continuous))

def primitive (F : C(Time×ℝ,ℝ)) (y : C(Time,ℝ)) (s : ℝ) : ℝ :=
  ∫ t in 0..s,integrand F y t

theorem primitive_derivative (F : C(Time×ℝ,ℝ)) (y : C(Time,ℝ)) (s : ℝ) :
    HasDerivAt (primitive F y) (integrand F y s) s := by
  have h := integrand_continuous F y
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    (h.continuousOn.stronglyMeasurableAtFilter isOpen_univ s (by simp)) h.continuousAt

def picard (F : C(Time×ℝ,ℝ)) (y : C(Time,ℝ)) : C(Time,ℝ) where
  toFun t := primitive F y t.val
  continuous_toFun :=
    (continuous_iff_continuousAt.mpr (fun t=>(primitive_derivative F y t).continuousAt)).comp
      continuous_subtype_val

theorem picard_contraction_integrated (F : C(Time×ℝ,ℝ)) (L : C(Time,ℝ))
    (hL : ∀t,0≤L t) (small : (∫s in (0:ℝ)..1,L (ParallelIVP.clamp s))≤1/2)
    (price : ∀t:Time,∀a b:ℝ,‖F (t,a)-F (t,b)‖≤L t*‖a-b‖) :
    ContractingWith (1/2:ℝ≥0) (picard F) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  norm_num
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖primitive F u t.val-primitive F v t.val‖≤_
  unfold primitive
  rw [←intervalIntegral.integral_sub ((integrand_continuous F u).intervalIntegrable _ _)
    ((integrand_continuous F v).intervalIntegrable _ _)]
  let ℓ : ℝ→ℝ := fun s=>L (ParallelIVP.clamp s)
  have cℓ : Continuous ℓ := L.continuous.comp ParallelIVP.clamp_continuous
  have hℓ : ∀s,0≤ℓ s := fun s=>hL (ParallelIVP.clamp s)
  let B := ‖u-v‖
  have B0 : 0≤B := norm_nonneg _
  have h (s : ℝ) : ‖integrand F u s-integrand F v s‖≤ℓ s*B :=
    (price (ParallelIVP.clamp s) (u (ParallelIVP.clamp s)) (v (ParallelIVP.clamp s))).trans
      (mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm (ParallelIVP.clamp s)) (hℓ s))
  have P := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) t.property.1
    (Eventually.of_forall (fun s _=>h s)) (show IntervalIntegrable (fun s=>ℓ s*B) volume 0 t.val from (cℓ.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at P
  have Q : (∫s in (0:ℝ)..t.val, ℓ s)≤∫s in (0:ℝ)..1,ℓ s :=
    intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
      (Eventually.of_forall hℓ) (cℓ.intervalIntegrable _ _)
  exact P.trans (mul_le_mul_of_nonneg_right (Q.trans small) B0)

theorem solve_integrated_vertical_ODE (F : C(Time×ℝ,ℝ)) (L M : C(Time,ℝ))
    (hL : ∀t,0≤L t) (small : (∫s in (0:ℝ)..1,L (ParallelIVP.clamp s))≤1/2)
    (price : ∀t:Time,∀a b:ℝ,‖F (t,a)-F (t,b)‖≤L t*‖a-b‖)
    (amplitude : ∀t:Time,∀a:ℝ,‖F (t,a)‖≤M t) :
    ∃ y : ℝ→ℝ,y 0=0 ∧ ∀t:Time,
      HasDerivAt y (F (t,y t.val)) t.val ∧ ‖y t.val‖≤∫s in 0..t.val,M (ParallelIVP.clamp s) := by
  have H := picard_contraction_integrated F L hL small price
  let f : C(Time,ℝ) := H.fixedPoint (picard F)
  let y := primitive F f
  refine ⟨y,by simp [y,primitive],?_⟩
  intro t
  have eq : f t=y t.val := by
    exact (congrArg (fun w:C(Time,ℝ)=>w t) H.fixedPoint_isFixedPt).symm
  have c := primitive_derivative F f t.val
  have value : integrand F f t.val=F (t,y t.val) := by
    rw [integrand,ParallelIVP.clamp_eq,eq]
  rw [value] at c
  refine ⟨c,?_⟩
  exact intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) t.property.1
    (Eventually.of_forall fun s _=>amplitude (ParallelIVP.clamp s) (f (ParallelIVP.clamp s)))
    ((M.continuous.comp ParallelIVP.clamp_continuous).intervalIntegrable _ _)

end RadialLiftIVP
end
end EMClassification
#print axioms EMClassification.RadialLiftIVP.picard_contraction_integrated
#print axioms EMClassification.RadialLiftIVP.solve_integrated_vertical_ODE
