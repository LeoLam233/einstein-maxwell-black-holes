import TOD4_TOD5_S1_ACTUAL_MOVED_TRUE_CONE_PAYS_ONLY_LINEAR_HEIGHT_COST_BY_OLD_OBSERVER_PUSH_R2
import TOD4_TOD5_S1_ACTUAL_THE_SAME_NATIVE_METRIC_AND_OBSERVER_LIPSCHITZ_PRICES_PAY_THE_MOVED_CONE_FOR_INWARD_SMOOTHING_R4
namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 13000000 in
/-- On the original strictly spacelike interpolation annulus
it is enough that the cutoff displacement itself is smooth.
Its actual height and derivative bounds on the same compact
buffer spend the old strict margin against the cone at the
*moved* graph. The cutoff need not preserve the lower
sinh-clock derivative on the interpolation region. -/
theorem actualS1_an_actual_smooth_cutoff_displacement_on_the_old_strict_annulus_pays_a_moved_conormal_margin
    (s d : E→ℝ) (K : Set E) (KC : IsCompact K)
    (sD : ∀ x∈K,DifferentiableAt ℝ s x) (dS : ∀ x∈K,ContDiffAt ℝ ∞ d x)
    (U : Set (ℝ×E)) (g : (ℝ×E)→(ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ)
    (C : NNReal) (gL : LipschitzOnWith C g U)
    (δ κ m : ℝ) (δ₀ : 0<δ) (κ₀ : 0<κ) (m₀ : 0<m)
    (buffer : ∀ x∈K,∀ t,|t-s x|≤δ→(t,x)∈U)
    (tt : ∀ q∈U,g q (1,0) (1,0)≤0)
    (sym : ∀ q∈U,∀ v,g q (1,0) v=g q v (1,0))
    (cross : ∀ q∈U,∀ v : ℝ×E,‖v‖=1→g q v v≤0→g q v (1,0)≤0→g q v (1,0)≤ -2*κ)
    (old : ∀ x∈K,∀ v : ℝ×E,g (s x,x) v v≤0→g (s x,x) v (1,0)<0→
      m*‖v‖≤v.1-fderiv ℝ s x v.2) :
    ∃ ε₀>0,∀ ε∈Ioo (0:ℝ) ε₀,
      let h := fun x=>s x+ε*d x
      (∀ x∈K,|h x-s x|≤δ)∧
      ∀ x∈K,∀ v : ℝ×E,‖v‖=1→g (h x,x) v v≤0→g (h x,x) v (1,0)≤0→
        m/4≤v.1-fderiv ℝ h x v.2 := by
  have dc : ContinuousOn d K := fun x X=>(dS x X).continuousAt.continuousWithinAt
  have dj : ContinuousOn (fderiv ℝ d) K := fun x X=>
    ((dS x X).fderiv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨a,aa⟩ := KC.exists_bound_of_continuousOn dc
  obtain ⟨b,bb⟩ := KC.exists_bound_of_continuousOn dj
  let B := |a|+|b|
  have B₀ : 0≤B := by positivity
  have dv (x : E) (X : x∈K) : |d x|≤B :=
    ((show |d x|≤a from aa x X).trans (le_abs_self _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have dOp (x : E) (X : x∈K) : ‖fderiv ℝ d x‖≤B :=
    ((bb x X).trans (le_abs_self _)).trans (le_add_of_nonneg_left (abs_nonneg _))
  let L := (C:ℝ)/(2*κ)
  have L₀ : 0≤L := div_nonneg C.property (by positivity)
  have coeff : (C:ℝ)≤2*L*κ := by
    have E := div_mul_cancel₀ (C:ℝ) (show (2:ℝ)*κ≠0 by positivity)
    dsimp [L]
    nlinarith only [E]
  let b₀ := min δ (min κ (min (1/2:ℝ) (m/4)))
  have bpos : 0<b₀ := lt_min δ₀ (lt_min κ₀ (lt_min (by norm_num) (by positivity)))
  let M := 1+B+(C:ℝ)*B+L*B+(L+1)*B
  have M₀ : 0<M := by dsimp [M]; positivity
  have CB : 0≤(C:ℝ)*B := mul_nonneg C.property B₀
  have LB : 0≤L*B := mul_nonneg L₀ B₀
  have SB : 0≤(L+1)*B := mul_nonneg (add_nonneg L₀ zero_le_one) B₀
  have BM : B≤M := by unfold M; linarith only [CB,LB,SB]
  have CM : (C:ℝ)*B≤M := by unfold M; linarith only [B₀,LB,SB]
  have LM : L*B≤M := by unfold M; linarith only [B₀,CB,SB]
  have SM : (L+1)*B≤M := by unfold M; linarith only [B₀,CB,LB]
  refine ⟨b₀/M,div_pos bpos M₀,?_⟩
  intro ε eps h
  have sell : ε*M≤b₀ := (le_div_iff₀ M₀).mp eps.2.le
  have price (x : E) : |h x-s x|=ε*|d x| := by
    have t : h x-s x=ε*d x := by dsimp only [h]; ring
    rw [t,abs_mul,abs_of_pos eps.1]
  have same (x : E) (X : x∈K) : |h x-s x|≤δ := by
    rw [price x]
    exact (mul_le_mul_of_nonneg_left ((dv x X).trans BM) eps.1.le).trans
      (sell.trans (min_le_left _ _))
  refine ⟨same,?_⟩
  intro x X v Vv Vc Vf
  let q := (s x,x)
  let q' := (h x,x)
  let t : ℝ×E := (1,0)
  let a := |h x-s x|
  have Q : q∈U := buffer x X (s x) (by simpa only [sub_self,abs_zero] using δ₀.le)
  have Q' : q'∈U := buffer x X (h x) (same x X)
  have tN : ‖t‖=1 := by simp [t,Prod.norm_def]
  have aD : dist q q'=a := by
    rw [dist_eq_norm,show q-q'=((s x-h x),0) by simp [q,q'],
      Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs,abs_sub_comm]
  have aB : a≤ε*B := by
    change |h x-s x|≤ε*B
    rw [price x]
    exact mul_le_mul_of_nonneg_left (dv x X) eps.1.le
  have bκ : b₀≤κ := (min_le_right _ _).trans (min_le_left _ _)
  have bh : b₀≤(1/2:ℝ) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have bm : b₀≤m/4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have tC : LipschitzOnWith 0 (fun _ : ℝ×E=>t) U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro _ _ _ _
    simp
  have smallC : (C:ℝ)*a≤κ := by
    calc
      _≤(C:ℝ)*(ε*B) := mul_le_mul_of_nonneg_left aB C.property
      _=ε*((C:ℝ)*B) := by ring
      _≤_ := (mul_le_mul_of_nonneg_left CM eps.1.le).trans (sell.trans bκ)
  have smallL : L*a≤1/2 := by
    calc
      _≤L*(ε*B) := mul_le_mul_of_nonneg_left aB L₀
      _=ε*(L*B) := by ring
      _≤_ := (mul_le_mul_of_nonneg_left LM eps.1.le).trans (sell.trans bh)
  have paid : ((C:ℝ)*‖t‖+‖g q'‖*((0:NNReal):ℝ))*dist q q'≤κ := by
    simpa only [aD,tN,NNReal.coe_zero,mul_zero,add_zero,mul_one] using smallC
  obtain ⟨sq,sign⟩ := actualS1_same_native_metric_and_observer_lipschitz_bounds_pay_the_shifted_unit_cone_and_its_future_sign
    U g (fun _=>t) gL tC Q Q' v Vv ‖t‖ ‖g q'‖ κ le_rfl le_rfl κ₀ paid Vc
      (cross q' Q' v Vv Vc Vf)
  let oldL : (ℝ×E)→L[ℝ]ℝ :=
    ContinuousLinearMap.fst ℝ ℝ E-(fderiv ℝ s x).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have oldEval (u : ℝ×E) : oldL u=u.1-fderiv ℝ s x u.2 := rfl
  have pay := actualS1_moved_original_cone_loses_at_most_old_observer_conormal_times_height
    (g q) v t oldL a C κ L m 1 (abs_nonneg _) κ₀ L₀ coeff m₀.le
    (by rwa [aD] at sq) (tt q Q) (sym q Q v) sign Vv
    (by rwa [tN,mul_one]) (fun v G F=>old x X v G F) (by rw [oldEval]; simp [t])
  have diff := (sD x X).hasFDerivAt.add (((dS x X).differentiableAt (by simp)).hasFDerivAt.const_smul ε)
  have dif : v.1-fderiv ℝ h x v.2=oldL v-ε*fderiv ℝ d x v.2 := by
    change HasFDerivAt h _ x at diff
    rw [diff.fderiv,oldEval]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  have vB : ‖v.2‖≤1 := by rw [←Vv]; exact le_max_right _ _
  have dB : ε*fderiv ℝ d x v.2≤ε*B := by
    apply mul_le_mul_of_nonneg_left _ eps.1.le
    exact (le_abs_self _).trans (((fderiv ℝ d x).le_opNorm v.2).trans
      (by simpa using mul_le_mul (dOp x X) vB (norm_nonneg _) B₀))
  have cost : L*a+ε*B≤m/4 := by
    calc
      _≤L*(ε*B)+ε*B := add_le_add (mul_le_mul_of_nonneg_left aB L₀) le_rfl
      _=ε*((L+1)*B) := by ring
      _≤_ := (mul_le_mul_of_nonneg_left SM eps.1.le).trans (sell.trans bm)
  rw [dif]
  nlinarith only [pay,dB,cost]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_an_actual_smooth_cutoff_displacement_on_the_old_strict_annulus_pays_a_moved_conormal_margin
