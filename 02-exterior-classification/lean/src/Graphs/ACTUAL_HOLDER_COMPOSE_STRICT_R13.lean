import TOD4_GRAPH_ACTUAL_HOLDER_SECANT_DEFECT_R4
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The actual scalar coefficient map of the closed graph
continuation is strictly Fréchet differentiable in its fixed
Hölder Banach carrier. Its derivative multiplies by the actual
pointwise derivative of the original scalar nonlinearity. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Asymptotics
open scoped Topology BoundedContinuousFunction ContDiff BigOperators
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem actualFilling_holder_continuous_of_pointwise
    (α C : ℝ) (α₀ : 0<α) (f : X→ℝ) (F : ∀ x y,|f x-f y|≤C*dist x y^α) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have N : ContinuousAt (fun y : X=>dist y x) x := (continuous_id.dist continuous_const).continuousAt
  have J : Tendsto (fun y : X=>C*dist y x^α) (𝓝 x) (𝓝 0) := by
    have E := (N.rpow_const (Or.inr α₀.le)).tendsto.const_mul C
    simpa only [dist_self,Real.zero_rpow α₀.ne',mul_zero] using E
  filter_upwards [J (Iio_mem_nhds hε)] with y hy
  rw [Real.dist_eq]
  exact (F y x).trans_lt hy

def actualFillingHolderComp (α : ℝ) (F : ℝ→ℝ) (Fc : Continuous F)
    (K : ℝ) (K₀ : 0≤K) (lip : ∀ r s,|F r-F s|≤K*|r-s|)
    (u : actualGraphHolderSubmodule X α) : actualGraphHolderSubmodule X α :=
  actualGraphHolderBundle α (fun x=>F (u.val.1 x)) (Fc.comp u.val.1.continuous)
    (|F 0|+K*‖u‖) (K*‖u‖)
    (fun x=>by
      rw [show F (u.val.1 x)=F (u.val.1 x)-F 0+F 0 by ring]
      refine (abs_add_le _ _).trans ?_
      have e : |F (u.val.1 x)-F 0|≤K*‖u‖ := (lip (u.val.1 x) 0).trans (by
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (actualGraphHolder_carries_same_value_bound α u x) K₀)
      exact (add_le_add e (le_refl |F 0|)).trans_eq (add_comm _ _))
    (fun x y=>(lip _ _).trans ((mul_le_mul_of_nonneg_left
      (actualGraphHolder_carries_same_holder_seminorm X α u x y) K₀).trans_eq (by ring)))

def actualFillingHolderMulCLM (α : ℝ) (u : actualGraphHolderSubmodule X α) :
    actualGraphHolderSubmodule X α→L[ℝ]actualGraphHolderSubmodule X α := by
  let P : actualGraphHolderSubmodule X α →ₗ[ℝ] actualGraphHolderSubmodule X α :=
    { toFun := actualGraphHolderPairMul α u
      map_add' := fun v w=>(actualGraphHolderPair_product_bilinear (X:=X) α).add_right u v w
      map_smul' := fun r v=>(actualGraphHolderPair_product_bilinear (X:=X) α).smul_right r u v }
  refine ⟨P,?_⟩
  change Continuous (actualGraphHolderPairMul α u)
  exact (actualGraphHolderPair_product_bilinear (X:=X) α).continuous.comp
    (continuous_const.prodMk continuous_id)
set_option maxHeartbeats 1650000 in
theorem actualFillingHolder_comp_strict_derivative (α : ℝ) (α₀ : 0<α)
    (F g g' : ℝ→ℝ) (F' : ∀ z,HasDerivAt F (g z) z) (gD : ∀ z,HasDerivAt g (g' z) z)
    (Fc : Continuous F) (gc : Continuous g) (gC : Continuous g')
    (K M L : ℝ) (K₀ : 0≤K) (M₀ : 0≤M) (L₀ : 0≤L)
    (FX : ∀ v w,|F v-F w|≤K*|v-w|)
    (gX : ∀ v w,|g v-g w|≤M*|v-w|)
    (bound : ∀ z,|g' z|≤M) (lip : ∀ v w,|g' v-g' w|≤L*|v-w|)
    (u : actualGraphHolderSubmodule X α) :
    HasStrictFDerivAt (𝕜:=ℝ) (actualFillingHolderComp α F Fc K K₀ FX)
      (actualFillingHolderMulCLM α (actualFillingHolderComp α g gc M M₀ gX u)) u := by
  let H := actualGraphHolderSubmodule X α
  let P : H→H := actualFillingHolderComp α F Fc K K₀ FX
  let Q : H := actualFillingHolderComp α g gc M M₀ gX u
  let A : H→L[ℝ] H := actualFillingHolderMulCLM α Q
  let k := fun z : H×H => 2*(M+L*(‖z.1‖+‖z.2‖+‖u‖))*(‖z.1-u‖+‖z.2-u‖)
  have E (a b : H) : ‖P a-P b-A (a-b)‖≤k (a,b)*‖a-b‖ := by
    let R := fun x=>actualFillingSecant g (a.val.1 x) (b.val.1 x)-g (u.val.1 x)
    let η := ‖a-u‖+‖b-u‖
    let B := ‖a‖+‖b‖+‖u‖
    let C := (M+L*B)*η
    have η₀ : 0≤η := add_nonneg (norm_nonneg (a-u)) (norm_nonneg (b-u))
    have B₀ : 0≤B := add_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg u)
    have C₀ : 0≤C := mul_nonneg (add_nonneg M₀ (mul_nonneg L₀ B₀)) η₀
    obtain ⟨V,W⟩ := actualFilling_holder_secant_defect_uniform α a b u g g' gD gc gC M L L₀ bound lip
    have V' (x : X) : |R x|≤C := (V x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg L₀ B₀)) η₀)
    have RC := actualFilling_holder_continuous_of_pointwise α C α₀ R W
    let r : H := actualGraphHolderBundle α R RC C C V' W
    have nr : ‖r‖≤C := by
      have Z := actualGraphHolderPointwise_norm_from_same_prices α r C C C₀ C₀ V' W
      simpa only [max_self] using Z
    have law : P a-P b-A (a-b)=actualGraphHolderPairMul α r (a-b) := by
      apply actualGraphHolderPair_ext_value
      intro x
      have AA : A (a-b)=actualGraphHolderPairMul α Q (a-b) := rfl
      simp only [AA,Submodule.coe_sub,Prod.fst_sub,BoundedContinuousFunction.sub_apply,
        actualGraphHolderPairMul_reads_same_value]
      change F (a.val.1 x)-F (b.val.1 x)-g (u.val.1 x)*(a.val.1 x-b.val.1 x)=
        R x*(a.val.1 x-b.val.1 x)
      rw [actualFilling_secant_recovers_value_difference F g F' gc]
      dsimp [R]
      ring
    rw [law]
    exact (actualGraphHolderPair_product_norm α r (a-b)).trans
      (show 2 * ‖r‖ * ‖a-b‖ ≤ k (a,b) * ‖a-b‖ by
        have f : 2*‖r‖≤2*C := mul_le_mul_of_nonneg_left nr (by norm_num)
        have j := mul_le_mul_of_nonneg_right f (norm_nonneg (a-b))
        simpa only [k,C,B,η,mul_assoc] using j)
  apply HasStrictFDerivAt.of_isLittleO (𝕜:=ℝ) (f:=P) (f':=A) (x:=u)
  apply isLittleO_iff.mpr
  intro ε ε₀
  have c₁ : Continuous (Prod.fst : H×H→H) := continuous_fst
  have c₂ : Continuous (Prod.snd : H×H→H) := continuous_snd
  have nH : Continuous (norm : H→ℝ) := by
    change Continuous (fun z : H=>‖(z.val : ActualGraphHolderPairAmbient X)‖)
    exact continuous_norm.comp continuous_subtype_val
  have cB₁ : Continuous (fun z : H×H=>‖z.1‖) := nH.comp c₁
  have cB₂ : Continuous (fun z : H×H=>‖z.2‖) := nH.comp c₂
  have cB : Continuous (fun z : H×H=>‖z.1‖+‖z.2‖+‖u‖) :=
    (cB₁.add cB₂).add (continuous_const (y:=‖u‖))
  let Ambient := ActualGraphHolderPairAmbient X
  have A₁ : Continuous (fun z : H×H=>(z.1.val : Ambient)) := continuous_subtype_val.comp c₁
  have A₂ : Continuous (fun z : H×H=>(z.2.val : Ambient)) := continuous_subtype_val.comp c₂
  have d₁ : Continuous (fun z : H×H=>((z.1.val:Ambient)-u.val)) := A₁.sub (continuous_const (y:=(u.val:Ambient)))
  have d₂ : Continuous (fun z : H×H=>((z.2.val:Ambient)-u.val)) := A₂.sub (continuous_const (y:=(u.val:Ambient)))
  have cη : Continuous (fun z : H×H=>‖z.1-u‖+‖z.2-u‖) := by
    change Continuous (fun z : H×H=>‖(z.1.val:Ambient)-u.val‖+‖(z.2.val:Ambient)-u.val‖)
    exact d₁.norm.add d₂.norm
  have kc : Continuous k :=
    ((continuous_const (y:=2)).mul ((continuous_const (y:=M)).add
      ((continuous_const (y:=L)).mul cB))).mul cη
  have T : Tendsto k (𝓝 (u,u)) (𝓝 0) := by
    have J := kc.continuousAt.tendsto (x:=(u,u))
    simpa [k] using J
  filter_upwards [T (Iio_mem_nhds ε₀)] with z hz
  have n : 0 ≤ ‖z.1-z.2‖ := norm_nonneg (z.1-z.2)
  exact (E z.1 z.2).trans (mul_le_mul_of_nonneg_right (le_of_lt hz) n)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_holder_continuous_of_pointwise
#print axioms EMClassification.Tod4.actualFillingHolder_comp_strict_derivative
