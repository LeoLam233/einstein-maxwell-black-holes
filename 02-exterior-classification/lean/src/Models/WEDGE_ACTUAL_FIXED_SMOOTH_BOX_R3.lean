import GEODESIC_ACTUAL_PHASE_LOCAL_SOLVE_FIXED_BOX
import TOD2_WEDGE_PATH_NEMYTSKII_ALL_R4
import TOD2_WEDGE_ACTUAL_VOLTERRA_CONTINUOUS_BRANCH_REGULARITY
import TOD2_WEDGE_ACTUAL_PATH_RESIDUAL_CONTINUOUS_LOCAL_SOLVE

/-! A parametric fixed box with an explicit local
Lipschitz-comparison radius. This is the common box used
by the candidate and the true inside arc, and the time
is chosen before choosing an inward anchor. -/
namespace EMClassification.GeodesicPath
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 4200000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]

theorem actualWedgePhase_fixedBox_smooth_comparison
    (F:E→E) (f:ContDiff ℝ ∞ F) (p:E) (fp:F p=0) :
    ∃(T K r:ℝ) (T0:0<T),0<K ∧ 0<r ∧ T*K<1 ∧
      (∀x∈Metric.ball p r,∀y∈Metric.ball p r,‖F x-F y‖≤K*‖x-y‖) ∧
      ∃O:Set E,IsOpen O ∧ p∈O ∧ ∃u:E→C(TimeBox T,E),
        ContDiffOn ℝ ∞ u O ∧ u p=ContinuousMap.const _ p ∧
          ∀x∈O,(∀t:TimeBox T,u x t∈Metric.ball p r) ∧
            u x=ContinuousMap.const _ x+
              pathPrimitiveCLM T T0.le (pathPostcompose F f.continuous (u x)) := by
  obtain ⟨dF,f₁⟩ := contDiff_infty_iff_fderiv.mp f
  let A := fderiv ℝ F p
  let K := ‖A‖+1
  have K0 : 0<K := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have Kp : ‖A‖<K := lt_add_of_pos_right _ zero_lt_one
  let T := 1/(2*K)
  have T0 : 0<T := div_pos zero_lt_one (by positivity)
  have Tprice : T*K<1 := by
    unfold T
    have e : 1/(2*K)*K=1/2 := by field_simp [K0.ne']
    rw [e]
    norm_num
  have fd (x:E) := dF x
  have nearby : ∀ᶠ x in 𝓝 p,‖fderiv ℝ F x‖<K :=
    f₁.continuous.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds Kp)
  obtain ⟨r,r0,Br⟩ := Metric.mem_nhds_iff.mp nearby
  have price (x:E) (hx:x∈Metric.ball p r) (y:E) (hy:y∈Metric.ball p r) :
      ‖F x-F y‖≤K*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (f:=F) (fun z _=>fd z)
      (fun z hz=>(Br hz).le) (convex_ball p r) hy hx
  let B := C(TimeBox T,E)
  let Z : E→L[ℝ] B := ContinuousLinearMap.const ℝ (TimeBox T)
  let I : B→L[ℝ] B := pathPrimitiveCLM T T0.le
  let S : B→B := pathPostcompose F f.continuous
  let q : B := ContinuousMap.const _ p
  let d₀ := ContinuousMap.const (TimeBox T) A
  let D : B→L[ℝ] B := pointwiseAction d₀
  have hD : ‖D‖≤‖A‖ :=
    (pointwiseAction_norm_le _).trans ((d₀.norm_le (norm_nonneg _)).mpr fun _=>le_rfl)
  have op : ‖I.comp D‖<1 := calc
    _≤‖I‖*‖D‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _≤T*K := mul_le_mul (pathPrimitiveCLM_norm_le (E:=E) T T0.le) (hD.trans Kp.le) (ContinuousLinearMap.opNorm_nonneg D) T0.le
    _<1 := Tprice
  have hS : HasFDerivAt S D q := by
    exact pathPostcompose_hasFDerivAt_of_continuousDerivative F f.continuous dF f₁.continuous q
  have h₀ : S q=0 := by ext t; exact fp
  have seed : q=Z p+I (S q) := by rw [h₀,map_zero,add_zero];rfl
  have Sr : ContDiff ℝ ∞ S := pathPostcompose_contDiff_all F f
  have Fres : ContDiff ℝ ∞ (actualPathResidual Z I S) := by
    unfold actualPathResidual
    exact contDiff_fst.prodMk ((contDiff_snd.sub (Z.contDiff.comp contDiff_fst)).sub
      (I.contDiff.comp (Sr.comp contDiff_snd)))
  have fr := Fres.contDiffAt (x:=(p,q))
  obtain ⟨O,Oo,pO,u,u₀,uR,uCont,sol⟩ := actualPathResidual_localSolve_continuous Z I S p q D (n:=∞)
    (by decide) seed hS op fr
  have closeness : ∀ᶠ x in 𝓝 p,‖u x-q‖<r := by
    have c : ContinuousAt (fun y=>‖u y-q‖) p := (uR.continuousAt.sub continuousAt_const).norm
    have e : ‖u p-q‖<r := by rw [u₀,sub_self,norm_zero]; exact r0
    exact c.preimage_mem_nhds (Iio_mem_nhds e)
  obtain ⟨a,a0,A⟩ := Metric.mem_nhds_iff.mp closeness
  let U := O∩Metric.ball p a
  have Uo : IsOpen U := Oo.inter Metric.isOpen_ball
  have ball (x:E) (hx:x∈U) (t:TimeBox T) : u x t∈Metric.ball p r := by
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm]
    exact (ContinuousMap.norm_coe_le_norm (u x-q) t).trans_lt (A hx.2)
  have smooth : ContDiffOn ℝ ∞ u U := by
    intro x hx
    let d := pathPostcompose (fderiv ℝ F) f₁.continuous (u x)
    let Dₓ : B→L[ℝ] B := pointwiseAction d
    have hDₓ : ‖Dₓ‖≤K := (pointwiseAction_norm_le _).trans
      ((d.norm_le K0.le).mpr fun t=>(Br (ball x hx t)).le)
    have opₓ : ‖I.comp Dₓ‖<1 := calc
      _≤‖I‖*‖Dₓ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _≤T*K := mul_le_mul (pathPrimitiveCLM_norm_le (E:=E) T T0.le) hDₓ
          (ContinuousLinearMap.opNorm_nonneg Dₓ) T0.le
      _<1 := Tprice
    have hSₓ : HasFDerivAt S Dₓ (u x) :=
      pathPostcompose_hasFDerivAt_of_continuousDerivative F f.continuous dF f₁.continuous (u x)
    have ev : ∀ᶠ y in 𝓝 x, u y=Z y+I (S (u y)) :=
      (show ∀ᶠ y in 𝓝 x,y∈O from Oo.mem_nhds hx.1).mono sol
    exact (actualPathResidual_continuous_branch_contDiffAt Z I S x u Dₓ (by simp)
      ((uCont x hx.1).continuousAt (Oo.mem_nhds hx.1)) ev hSₓ opₓ
      Fres.contDiffAt).contDiffWithinAt
  refine ⟨T,K,r,T0,K0,r0,Tprice,price,U,Uo,⟨pO,Metric.mem_ball_self a0⟩,u,smooth,u₀,?_⟩
  intro x hx
  exact ⟨ball x hx,sol x hx.1⟩

end
end EMClassification.GeodesicPath
#print axioms EMClassification.GeodesicPath.actualWedgePhase_fixedBox_smooth_comparison
