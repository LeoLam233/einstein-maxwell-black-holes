import TOD4_TOD5_S1_ACTUAL_MOVED_TRUE_CONE_PAYS_ONLY_LINEAR_HEIGHT_COST_BY_OLD_OBSERVER_PUSH_R2

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A strictly future conormal margin on the actual unit cone
makes the kernel positive definite for that same physical metric.
It tests either sign of each candidate causal tangent and so uses
no auxiliary Euclidean notion of spacelikeness. -/
theorem actualS1_strict_true_future_conormal_margin_makes_its_kernel_physically_spacelike
    (g : E→L[ℝ]E→L[ℝ]ℝ) (W : E) (L : E→L[ℝ]ℝ) (c : ℝ)
    (c0 : 0<c)
    (margin : ∀ v : E,‖v‖=1→g v v≤0→g v W≤0→c≤L v) :
    ∀ w≠(0:E),L w=0→0<g w w := by
  have future (w : E) (N : w≠0) (Q : L w=0) (F : g w W≤0) (C : g w w≤0) : False := by
    let a := ‖w‖⁻¹
    have A : 0<a := inv_pos.mpr (norm_pos_iff.mpr N)
    have one : ‖a•w‖=1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos A]
      exact inv_mul_cancel₀ (norm_pos_iff.mpr N).ne'
    have causal : g (a•w) (a•w)≤0 := by
      simp only [map_smul,_root_.smul_apply,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos A.le (mul_nonpos_of_nonneg_of_nonpos A.le C)
    have sign : g (a•w) W≤0 := by
      simp only [map_smul,_root_.smul_apply,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos A.le F
    have P := margin (a•w) one causal sign
    rw [map_smul,Q,smul_zero] at P
    exact (not_lt_of_ge P) c0
  intro w N Q
  by_contra C
  have bad : g w w≤0 := le_of_not_gt C
  by_cases F : g w W≤0
  · exact future w N Q F bad
  · have E : g (-w) (-w)=g w w := by simp only [map_neg,_root_.neg_apply,neg_neg]
    have P : g (-w) W≤0 := by
      simp only [map_neg,_root_.neg_apply,neg_nonpos]
      exact le_of_not_ge F
    exact future (-w) (neg_ne_zero.mpr N) (by rw [map_neg,Q,neg_zero]) P (by rw [E]; exact bad)

/-- For the actual smooth height graph its derivative is precisely
the kernel of the original conormal, so the induced original
metric is strictly positive on every nonzero spatial tangent. -/
theorem actualS1_true_graph_height_margin_gives_spacelike_full_physical_graph_differential
    (g : (ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ) (W : ℝ×E) (h : E→ℝ)
    (x : E) (D : DifferentiableAt ℝ h x) (c : ℝ) (c0 : 0<c)
    (margin : ∀ v : ℝ×E,‖v‖=1→g v v≤0→g v W≤0→c≤v.1-fderiv ℝ h x v.2) :
    let P := fun y=>(h y,y)
    (∀ w : E,fderiv ℝ P x w=(fderiv ℝ h x w,w)) ∧
      ∀ w≠(0:E),0<g (fderiv ℝ P x w) (fderiv ℝ P x w) := by
  intro P
  have J : HasFDerivAt P ((fderiv ℝ h x).prod (ContinuousLinearMap.id ℝ E)) x :=
    D.hasFDerivAt.prodMk (hasFDerivAt_id x)
  have read (w : E) : fderiv ℝ P x w=(fderiv ℝ h x w,w) := by
    rw [J.fderiv]
    rfl
  let L : (ℝ×E)→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ ℝ E-
    (fderiv ℝ h x).comp (ContinuousLinearMap.snd ℝ ℝ E)
  refine ⟨read,fun w N=>?_⟩
  let v := fderiv ℝ P x w
  have V₀ : v≠0 := by
    intro Hv
    have H' : (fderiv ℝ h x w,w)=(0:ℝ×E) := (read w).symm.trans Hv
    exact N (congrArg Prod.snd H')
  have ker : L v=0 := by
    change v.1-fderiv ℝ h x v.2=0
    rw [show v=(fderiv ℝ h x w,w) from read w,sub_self]
  exact actualS1_strict_true_future_conormal_margin_makes_its_kernel_physically_spacelike g W L c c0 margin v V₀ ker

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_strict_true_future_conormal_margin_makes_its_kernel_physically_spacelike
#print axioms EMClassification.Tod4.actualS1_true_graph_height_margin_gives_spacelike_full_physical_graph_differential

