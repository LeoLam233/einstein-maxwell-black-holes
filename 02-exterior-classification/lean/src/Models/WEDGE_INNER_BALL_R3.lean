import TOD2_WEDGE_EXIT_R2
import TOD2_WEDGE_UNIFORM_ANGLE_R3
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Construct the fixed true interior ball from the original gap
Taylor estimate. Both the gradient-dominated cone and the
positive-gap-dominated ball use the same first-exit lemma. -/
namespace EMClassification
open Set Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 3300000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem original_wedge_actual_dual_direction (P : E→L[ℝ]ℝ) :
    ∃u:E,‖u‖≤1 ∧ P u=‖P‖ := by
  let v := (InnerProductSpace.toDual ℝ E).symm P
  have vv : ‖v‖=‖P‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map P
  by_cases vz : v=0
  · have z : ‖P‖=0 := by rw [←vv,vz,norm_zero]
    exact ⟨0,by simp,by rw [map_zero,z]⟩
  · have p := norm_pos_iff.mpr vz
    let u := ‖v‖⁻¹ • v
    refine ⟨u,?_,?_⟩
    · dsimp [u]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
    · calc
        P u = inner ℝ v u := InnerProductSpace.toDual_symm_apply.symm
        _ = ‖v‖ := by dsimp [u];rw [real_inner_smul_right,real_inner_self_eq_norm_sq];field_simp [p.ne']
        _ = ‖P‖ := vv

theorem original_wedge_true_early_interior_ball
    (f : E→ℝ) (P : E→E→L[ℝ]ℝ) (C l : ℝ) (x : E)
    (cf : Continuous f) (hx : 0<f x) (hC : 0≤C) (hl : 0<l)
    (short : l≤1/8) (small : 16*C*l≤1)
    (Taylor : ∀w:E,‖w‖≤2*l→∀ t∈Icc (0:ℝ) 1,
      (∀s∈Icc (0:ℝ) t,0<f (x+s • w))→
      |f (x+t • w)-f x-t*P x w|≤C*(f x+‖P x‖)*‖w‖^2*t^2) :
    ∃u:E,‖u‖≤1 ∧ ∀y∈Metric.ball (x+l • u) (l/4),0<f y ∧ f y≤2*(f x+‖P x‖) := by
  obtain ⟨u,hu,uP⟩ := original_wedge_actual_dual_direction (P x)
  refine ⟨u,hu,?_⟩
  intro y hy
  let w := y-x
  let d := f x
  let q := ‖P x‖
  let m := d+q
  have q0 : 0≤q := norm_nonneg _
  have m0 : 0≤m := add_nonneg hx.le q0
  have hxw : x+w=y := by dsimp [w]; abel
  have dl : ‖w-l • u‖≤l/4 := by
    have e : w-l • u=y-(x+l • u) := by dsimp [w];abel
    rw [e,←dist_eq_norm]
    exact (Metric.mem_ball.mp hy).le
  have uw : ‖l • u‖≤l := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hu hl.le)
  have L : ‖w‖≤2*l := by
    have A := norm_add_le (w-l • u) (l • u)
    rw [sub_add_cancel] at A
    linarith only [A,dl,uw,hl.le]
  have L2 : ‖w‖^2≤4*l^2 := by
    nlinarith only [L,mul_nonneg (sub_nonneg.mpr L) (add_nonneg (by positivity : 0≤2*l) (norm_nonneg w))]
  have M (v:E) : |P x v|≤q*‖v‖ := by rw [←Real.norm_eq_abs];exact (P x).le_opNorm v
  have D : (3/4)*l*q≤P x w := by
    have lq := (abs_le.mp (M (w-l • u))).1
    have hi := mul_le_mul_of_nonneg_left dl q0
    rw [map_sub,map_smul,smul_eq_mul,uP] at lq
    nlinarith only [lq,hi]
  have E : -(2*l*q)≤P x w ∧ P x w≤2*l*q := by
    have H := (M w).trans (mul_le_mul_of_nonneg_left L q0)
    rw [show q*(2*l)=2*l*q by ring] at H
    exact abs_le.mp H
  let g := fun t:ℝ=>f (x+t • w)
  have cg : Continuous g := cf.comp (continuous_const.add (continuous_id.smul continuous_const))
  have g0 : g 0=d := by simp [g,d]
  have bound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (seg : ∀s∈Icc (0:ℝ) t,0<g s) :
      d/2≤g t ∧ g t≤2*m := by
    have H := Taylor w L t ht seg
    have s2 : t^2≤t := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have err : C*m*‖w‖^2*t^2≤4*C*m*l^2*t := by
      have A := mul_le_mul_of_nonneg_right L2 (mul_nonneg (mul_nonneg hC m0) (sq_nonneg t))
      have B := mul_le_mul_of_nonneg_left s2 (by positivity : 0≤4*C*m*l^2)
      nlinarith only [A,B]
    have e₁ := (abs_le.mp (H.trans err)).1
    have e₂ := (abs_le.mp (H.trans err)).2
    change -(4*C*m*l^2*t)≤g t-d-t*P x w at e₁
    change g t-d-t*P x w≤4*C*m*l^2*t at e₂
    have w1 := mul_le_mul_of_nonneg_left E.2 ht.1
    have ms := mul_le_mul_of_nonneg_right small (mul_nonneg (mul_nonneg m0 hl.le) ht.1)
    have hErr : 4*C*m*l^2*t≤(m*l*t)/4 := by nlinarith only [ms]
    have lt : l*t≤(1/8:ℝ) := (mul_le_mul_of_nonneg_left ht.2 hl.le).trans (by simpa only [mul_one] using short)
    have mPrice := mul_le_mul_of_nonneg_left lt m0
    have qPrice := mul_le_mul_of_nonneg_left lt q0
    have dPrice := mul_le_mul_of_nonneg_left lt hx.le
    have qPos : 0≤q*l*t := mul_nonneg (mul_nonneg q0 hl.le) ht.1
    have P := mul_le_mul_of_nonneg_left D ht.1
    have hlower : d+(1/2)*q*l*t-(1/4)*d*l*t≤g t := by
      have v : m*l*t=d*l*t+q*l*t := by dsimp [m];ring
      nlinarith only [e₁,hErr,P,v]
    have B : g t≤2*m := by
      have qm : q≤m := le_add_of_nonneg_left hx.le
      have dm : d≤m := le_add_of_nonneg_right q0
      nlinarith only [e₂,w1,hErr,mPrice,qPrice,dm,qm,m0]
    exact ⟨by nlinarith only [hlower,dPrice,hx,qPos],B⟩
  have all := original_wedge_positive_first_exit g 1 (d/2) (half_pos hx) cg
    (g0.symm ▸ hx) (fun t ht h=> (bound t ht h).1)
  have ht : (1:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have F := all 1 ht
  have B := (bound 1 ht all).2
  have g1 : g 1=f y := by simpa [g] using congrArg f hxw
  exact ⟨g1 ▸ F,g1 ▸ B⟩

end
end EMClassification
#print axioms EMClassification.original_wedge_actual_dual_direction
#print axioms EMClassification.original_wedge_true_early_interior_ball
