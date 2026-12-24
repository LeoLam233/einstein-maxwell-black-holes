import TOD2_NORM_WEIGHTED_FINITE_AFFINE_JETS_R2

/-! Differentiating a real nonvanishing denominator inside
the actual end.  This supplies q_a=b_a/b_z and the other
geometric inverses without another derivative reserve. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 4350
set_option maxHeartbeats 2250000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

theorem norm_original_inverse_ordinary_scalar_price
    (g : E→ℝ) (x u v : E) (gSmooth : ContDiffAt ℝ 2 g x)
    (A w z : ℝ) (a0 : 0≤A) (w0 : 0≤w) (z0 : 0≤z) (wz : w^2≤z)
    (B : (1/2:ℝ)≤g x)
    (U : |D g u x|≤A*w) (V : |D g v x|≤A*w)
    (H : |D (D g u) v x|≤A*z) :
    let a := fun y=>(g y)⁻¹
    NormActualTwoJetBudget a x u v (2+4*A+(16*A^2+4*A)) w z := by
  intro a
  have gp : 0<g x := lt_of_lt_of_le (by norm_num) B
  have av : 0<a x := inv_pos.mpr gp
  have az : a x≤2 := by
    change (g x)⁻¹≤2
    rw [inv_le_comm₀ gp (by norm_num : (0:ℝ)<2)]
    norm_num at B ⊢
    exact B
  have aSmooth : ContDiffAt ℝ 2 a x := gSmooth.inv gp.ne'
  have e : (fun y=>g y*a y)=ᶠ[𝓝 x] (fun _=>(1:ℝ)) :=
    (gSmooth.continuousAt.eventually (Ioi_mem_nhds gp)).mono
      (fun y hy=>mul_inv_cancel₀ (show g y≠0 from (show 0<g y from hy).ne'))
  have first (d : E) : D a d x=-(a x)^2*D g d x := by
    have P : D (fun y=>g y*a y) d x=0 := by
      unfold normActualOrdinaryPartial
      rw [e.fderiv_eq]
      simp
    rw [norm_actual_ordinary_partial_mul g a x d
      (gSmooth.differentiableAt (by decide)) (aSmooth.differentiableAt (by decide))] at P
    apply (mul_right_cancel₀ gp.ne')
    have eq : a x*g x=1 := inv_mul_cancel₀ gp.ne'
    calc
      D a d x*g x= -(D g d x*a x) := by linarith only [P]
      _= (-(a x)^2*D g d x)*g x := by
        rw [show (-(a x)^2*D g d x)*g x= -(D g d x*a x)*(a x*g x) by ring,eq,mul_one]
  have near : D (fun y=>g y*a y) u=ᶠ[𝓝 x] (fun _=>(0:ℝ)) := by
    have both := (gSmooth.eventually (by decide)).and
      (gSmooth.continuousAt.eventually (Ioi_mem_nhds gp))
    filter_upwards [both] with y hy
    have y₀ : 0<g y := hy.2
    have q : (fun t=>g t*a t)=ᶠ[𝓝 y] (fun _=>(1:ℝ)) :=
      (hy.1.continuousAt.eventually (Ioi_mem_nhds y₀)).mono
        (fun t ht=>mul_inv_cancel₀ (show g t≠0 from (show 0<g t from ht).ne'))
    unfold normActualOrdinaryPartial
    rw [q.fderiv_eq]
    simp
  have zero : D (D (fun y=>g y*a y) u) v x=0 := by
    change fderiv ℝ (D (fun y=>g y*a y) u) x v=0
    rw [near.fderiv_eq]
    simp
  have second := norm_actual_ordinary_second_partial_mul g a x u v gSmooth aSmooth
  dsimp only at second
  rw [zero] at second
  have pU : |D a u x|≤4*A*w := by
    rw [first,abs_mul,abs_neg,abs_pow,abs_of_pos av]
    have a2 : (a x)^2≤4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr az) (show 0≤2+a x by positivity)]
    exact (mul_le_mul a2 U (abs_nonneg _) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
  have pV : |D a v x|≤4*A*w := by
    rw [first,abs_mul,abs_neg,abs_pow,abs_of_pos av]
    have a2 : (a x)^2≤4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr az) (show 0≤2+a x by positivity)]
    exact (mul_le_mul a2 V (abs_nonneg _) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
  let T := D (D g u) v x*a x+D g u x*D a v x+D g v x*D a u x
  have exactSecond : D (D a u) v x= -T*a x := by
    have q : g x*a x=1 := mul_inv_cancel₀ gp.ne'
    have s : g x*D (D a u) v x= -T := by dsimp [T];linarith only [second]
    calc
      _=(g x*D (D a u) v x)*a x := by rw [show (g x*D (D a u) v x)*a x=
        (g x*a x)*D (D a u) v x by ring,q,one_mul]
      _=_ := by rw [s]
  have p₂ : |D (D a u) v x|≤(16*A^2+4*A)*z := by
    rw [exactSecond,abs_mul,abs_neg,abs_of_pos av]
    have sum := (abs_add_le (D (D g u) v x*a x+D g u x*D a v x)
      (D g v x*D a u x)).trans (add_le_add (abs_add_le _ _) le_rfl)
    have r := mul_le_mul H az av.le (mul_nonneg a0 z0)
    have s := mul_le_mul U pV (abs_nonneg _) (mul_nonneg a0 w0)
    have t := mul_le_mul V pU (abs_nonneg _) (mul_nonneg a0 w0)
    have c := mul_le_mul_of_nonneg_left wz (sq_nonneg A)
    simp only [abs_mul,abs_of_pos av] at sum
    have T₂ : |T|≤(8*A^2+2*A)*z := by
      unfold T
      exact sum.trans (by nlinarith only [r,s,t,c])
    exact (mul_le_mul T₂ az av.le (by positivity)).trans_eq (by ring)
  let C := 2+4*A+(16*A^2+4*A)
  have con₀ : 2≤C := by unfold C; nlinarith only [a0,sq_nonneg A]
  have con₁ : 4*A≤C := by unfold C; nlinarith only [a0,sq_nonneg A]
  have con₂ : 16*A^2+4*A≤C := by unfold C;linarith only [a0]
  exact ⟨aSmooth,(by simpa only [abs_of_pos av] using az : |a x|≤2).trans con₀,
    pU.trans (mul_le_mul_of_nonneg_right con₁ w0),pV.trans (mul_le_mul_of_nonneg_right con₁ w0),
    p₂.trans (mul_le_mul_of_nonneg_right con₂ z0)⟩

end
end EMClassification
#print axioms EMClassification.norm_original_inverse_ordinary_scalar_price

