import TOD2_NORM_WEIGHTED_FINITE_AFFINE_JETS_R2
import TOD2_NORM_ACTUAL_ORDINARY_SECOND_PRODUCT_R2

/-! Relative actual second jets of the physical Lorentz
density's square root in a fixed positive neighborhood. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
local notation "P" => normActualOrdinaryPartial

theorem norm_actual_relative_two_jet_positive_sqrt
    (f:SpaceModel→ℝ) (x:SpaceModel) (A w₀ w₁ w₂:ℝ)
    (A0:0≤A) (w0:0≤w₀) (w1:0≤w₁) (_w2:0≤w₂) (W:w₁^2≤w₂)
    (B:(1/2:ℝ)≤f x)
    (F:NormWeightedCartesianJet f 1 x (A*w₀) (A*w₁) (A*w₂)) :
    let C:=A+2*A^2
    NormWeightedCartesianJet (fun y=>Real.sqrt (f y)) 1 x (C*w₀) (C*w₁) (C*w₂) := by
  intro C
  let h:=fun y=>Real.sqrt (f y)
  have f0 : 0<f x := lt_of_lt_of_le (by norm_num) B
  have X : h x*h x=f x := Real.mul_self_sqrt f0.le
  have h0 : 0<h x := Real.sqrt_pos.mpr f0
  have hs : (1/2:ℝ)≤h x := by
    by_contra! K
    nlinarith only [B,X,mul_nonneg (sub_nonneg.mpr K.le) (show 0≤(1/2:ℝ)+h x by positivity)]
  have H : ContDiffAt ℝ 2 h x := F.reg.sqrt f0.ne'
  have Eq : (fun y=>h y*h y)=ᶠ[𝓝 x] f :=
    (F.reg.continuousAt.eventually (Ioi_mem_nhds f0)).mono (fun y Y=>Real.mul_self_sqrt Y.le)
  have First (v:SpaceModel) : 2*h x*P h v x=P f v x := by
    have K : P (fun y=>h y*h y) v x=P f v x := by unfold normActualOrdinaryPartial;rw [Eq.fderiv_eq]
    rw [norm_actual_ordinary_partial_mul h h x v (H.differentiableAt (by norm_num))
      (H.differentiableAt (by norm_num))] at K
    linarith only [K]
  have L (i:Ix3) : |P h (endUnitAxis i) x|≤A*w₁ := by
    have J := congrArg abs (First (endUnitAxis i))
    rw [abs_mul,abs_of_nonneg (show 0≤2*h x by positivity)] at J
    exact (show |P h (endUnitAxis i) x|≤2*h x*|P h (endUnitAxis i) x| by
      nlinarith only [mul_nonneg (show 0≤2*h x-1 by linarith only [hs])
        (abs_nonneg (P h (endUnitAxis i) x))]).trans (J.trans_le (F.first i))
  have V : |h x-1|≤A*w₀ := by
    have K : (h x-1)*(h x+1)=f x-1 := by linarith only [X]
    have R := congrArg abs K
    rw [abs_mul,abs_of_pos (show 0<h x+1 by positivity)] at R
    exact (show |h x-1|≤|h x-1| *(h x+1) by nlinarith only [mul_nonneg (abs_nonneg (h x-1)) h0.le]).trans
      (R.trans_le F.value)
  have Second (u v:SpaceModel) : 2*h x*P (P h u) v x=P (P f u) v x-2*P h u x*P h v x := by
    have Near : P (fun y=>h y*h y) u =ᶠ[𝓝 x] P f u := by
      filter_upwards [(F.reg.eventually (by norm_num : (2:WithTop ENat)≠∞)).and
        (F.reg.continuousAt.eventually (Ioi_mem_nhds f0))] with y Y
      have Q : (fun z=>h z*h z)=ᶠ[𝓝 y] f :=
        (Y.1.continuousAt.eventually (Ioi_mem_nhds Y.2)).mono (fun z Z=>Real.mul_self_sqrt Z.le)
      unfold normActualOrdinaryPartial
      rw [Q.fderiv_eq]
    have E : P (P (fun y=>h y*h y) u) v x=P (P f u) v x := by
      exact congrArg (fun D:SpaceModel→L[ℝ]ℝ=>D v) Near.fderiv_eq
    rw [norm_actual_ordinary_second_partial_mul h h x u v H H] at E
    linarith only [E]
  have C0 : A≤C := le_add_of_nonneg_right (by positivity)
  refine ⟨H,V.trans (mul_le_mul_of_nonneg_right C0 w0),
    fun i=>(L i).trans (mul_le_mul_of_nonneg_right C0 w1),?_⟩
  intro i j
  let u:=endUnitAxis i
  let v:=endUnitAxis j
  have E := congrArg abs (Second u v)
  rw [abs_mul,abs_of_nonneg (show 0≤2*h x by positivity)] at E
  have L2 : |P (P h u) v x|≤2*h x*|P (P h u) v x| := by
    nlinarith only [mul_nonneg (show 0≤2*h x-1 by linarith only [hs]) (abs_nonneg (P (P h u) v x))]
  refine L2.trans (E.trans_le ((abs_sub _ _).trans ?_))
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have P2 : 2*|P h u x| *|P h v x|≤2*A^2*w₂ := calc
    _≤(2*(A*w₁))*(A*w₁) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (L i) (by norm_num)) (L j) (abs_nonneg _) (by positivity)
    _=2*A^2*w₁^2 := by ring
    _≤_ := mul_le_mul_of_nonneg_left W (by positivity)
  exact (add_le_add (F.second i j) P2).trans_eq (by unfold C;ring)

end
end EMClassification
#print axioms EMClassification.norm_actual_relative_two_jet_positive_sqrt
