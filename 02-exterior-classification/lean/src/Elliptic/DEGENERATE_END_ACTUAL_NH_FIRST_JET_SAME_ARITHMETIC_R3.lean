import TOD4_DEGENERATE_END_ACTUAL_NH_ELECTROVAC_SAME_JET_LIMIT
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Arithmetic of true scalar first jets at a fixed written
point. Products, inverses and the physical positive volume
square root preserve convergence of the same fields and
their actual coordinate derivatives. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryPrimitive Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
variable {x : SpaceTimeModel}

structure ActualNHScalarFirstJetConvergence
    (x : SpaceTimeModel) (f : ℕ→SpaceTimeModel→ℝ) (F : SpaceTimeModel→ℝ) : Prop where
  diff : ∀ n,DifferentiableAt ℝ (f n) x
  diffLimit : DifferentiableAt ℝ F x
  value : Tendsto (fun n=>f n x) atTop (𝓝 (F x))
  axis : ∀ i,Tendsto (fun n=>chartPartial (f n) x i) atTop (𝓝 (chartPartial F x i))

namespace ActualNHScalarFirstJetConvergence

theorem constant (c : ℝ) :
    ActualNHScalarFirstJetConvergence x (fun _ _=>c) (fun _=>c) := by
  refine ⟨fun _=>differentiableAt_const c,differentiableAt_const c,tendsto_const_nhds,?_⟩
  intro i
  exact tendsto_const_nhds

theorem add {f g : ℕ→SpaceTimeModel→ℝ} {F G : SpaceTimeModel→ℝ}
    (a : ActualNHScalarFirstJetConvergence x f F) (b : ActualNHScalarFirstJetConvergence x g G) :
    ActualNHScalarFirstJetConvergence x (fun n y=>f n y+g n y) (fun y=>F y+G y) := by
  refine ⟨fun n=>(a.diff n).add (b.diff n),a.diffLimit.add b.diffLimit,a.value.add b.value,?_⟩
  intro i
  have d (u v : SpaceTimeModel→ℝ) (U : DifferentiableAt ℝ u x) (V : DifferentiableAt ℝ v x) :
      chartPartial (fun y=>u y+v y) x i=chartPartial u x i+chartPartial v x i := by
    change fderiv ℝ (u+v) x (eAxis i)=_
    rw [(U.hasFDerivAt.add V.hasFDerivAt).fderiv,_root_.add_apply]
    rfl
  simpa only [d _ _ a.diffLimit b.diffLimit,d _ _ (a.diff _) (b.diff _)] using (a.axis i).add (b.axis i)

theorem neg {f : ℕ→SpaceTimeModel→ℝ} {F : SpaceTimeModel→ℝ}
    (a : ActualNHScalarFirstJetConvergence x f F) :
    ActualNHScalarFirstJetConvergence x (fun n y=> -f n y) (fun y=> -F y) := by
  refine ⟨fun n=>(a.diff n).neg,a.diffLimit.neg,a.value.neg,?_⟩
  intro i
  have d (u : SpaceTimeModel→ℝ) (U : DifferentiableAt ℝ u x) :
      chartPartial (fun y=> -u y) x i= -chartPartial u x i := by
    change fderiv ℝ (-u) x (eAxis i)=_
    rw [U.hasFDerivAt.neg.fderiv,_root_.neg_apply]
    rfl
  simp_rw [d _ a.diffLimit,d _ (a.diff _)]
  exact (a.axis i).neg

theorem sub {f g : ℕ→SpaceTimeModel→ℝ} {F G : SpaceTimeModel→ℝ}
    (a : ActualNHScalarFirstJetConvergence x f F) (b : ActualNHScalarFirstJetConvergence x g G) :
    ActualNHScalarFirstJetConvergence x (fun n y=>f n y-g n y) (fun y=>F y-G y) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem mul {f g : ℕ→SpaceTimeModel→ℝ} {F G : SpaceTimeModel→ℝ}
    (a : ActualNHScalarFirstJetConvergence x f F) (b : ActualNHScalarFirstJetConvergence x g G) :
    ActualNHScalarFirstJetConvergence x (fun n y=>f n y*g n y) (fun y=>F y*G y) := by
  refine ⟨fun n=>(a.diff n).mul (b.diff n),a.diffLimit.mul b.diffLimit,a.value.mul b.value,?_⟩
  intro i
  have d (u v : SpaceTimeModel→ℝ) (U : DifferentiableAt ℝ u x) (V : DifferentiableAt ℝ v x) :
      chartPartial (fun y=>u y*v y) x i=u x*chartPartial v x i+v x*chartPartial u x i := by
    change fderiv ℝ (u*v) x (eAxis i)=_
    rw [(U.hasFDerivAt.mul V.hasFDerivAt).fderiv,_root_.add_apply,
      _root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
    rfl
  simp_rw [d _ _ a.diffLimit b.diffLimit,d _ _ (a.diff _) (b.diff _)]
  exact (a.value.mul (b.axis i)).add (b.value.mul (a.axis i))

theorem finSum {I : Type*} (s : Finset I)
    (f : I→ℕ→SpaceTimeModel→ℝ) (F : I→SpaceTimeModel→ℝ)
    (a : ∀ i∈s,ActualNHScalarFirstJetConvergence x (f i) (F i)) :
    ActualNHScalarFirstJetConvergence x (fun n y=>∑ i∈s,f i n y) (fun y=>∑ i∈s,F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant (x:=x) 0
  | insert i s ni ih =>
    rw [show (fun n y=>∑ j∈insert i s,f j n y)=(fun n y=>f i n y+∑ j∈s,f j n y) by
          funext n y; rw [Finset.sum_insert ni],
        show (fun y=>∑ j∈insert i s,F j y)=(fun y=>F i y+∑ j∈s,F j y) by
          funext y; rw [Finset.sum_insert ni]]
    exact (a i (Finset.mem_insert_self i s)).add (ih (fun j J=>a j (Finset.mem_insert_of_mem J)))

theorem finProd {I : Type*} (s : Finset I)
    (f : I→ℕ→SpaceTimeModel→ℝ) (F : I→SpaceTimeModel→ℝ)
    (a : ∀ i∈s,ActualNHScalarFirstJetConvergence x (f i) (F i)) :
    ActualNHScalarFirstJetConvergence x (fun n y=>∏ i∈s,f i n y) (fun y=>∏ i∈s,F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using constant (x:=x) 1
  | insert i s ni ih =>
    rw [show (fun n y=>∏ j∈insert i s,f j n y)=(fun n y=>f i n y*∏ j∈s,f j n y) by
          funext n y; rw [Finset.prod_insert ni],
        show (fun y=>∏ j∈insert i s,F j y)=(fun y=>F i y*∏ j∈s,F j y) by
          funext y; rw [Finset.prod_insert ni]]
    exact (a i (Finset.mem_insert_self i s)).mul (ih (fun j J=>a j (Finset.mem_insert_of_mem J)))

theorem inverse_axis_formula (f : SpaceTimeModel→ℝ) (h : DifferentiableAt ℝ f x)
    (z : f x≠0) (i : Ix4) :
    chartPartial (fun y=>(f y)⁻¹) x i= -((f x)⁻¹)^2*chartPartial f x i := by
  let g := fun y=>(f y)⁻¹
  have gd : DifferentiableAt ℝ g x := h.inv z
  have E : (fun y=>f y*g y)=ᶠ[𝓝 x](fun _=>(1:ℝ)) :=
    (h.continuousAt.eventually (isOpen_compl_singleton.eventually_mem z)).mono
      (fun y Y=>mul_inv_cancel₀ Y)
  have R := congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L (eAxis i)) E.fderiv_eq
  change fderiv ℝ (f*g) x (eAxis i)=_ at R
  rw [(h.hasFDerivAt.mul gd.hasFDerivAt).fderiv,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv] at R
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,_root_.zero_apply] at R
  change chartPartial g x i=_
  change f x*chartPartial g x i+g x*chartPartial f x i=0 at R
  apply (mul_right_cancel₀ z)
  have K : (f x)⁻¹*f x=1 := inv_mul_cancel₀ z
  calc
    _= -((f x)⁻¹*chartPartial f x i) := by linarith only [R]
    _= (-((f x)⁻¹)^2*chartPartial f x i)*f x := by
      rw [show (-((f x)⁻¹)^2*chartPartial f x i)*f x=
        -((f x)⁻¹*chartPartial f x i)*((f x)⁻¹*f x) by ring,K,mul_one]

theorem inv {f : ℕ→SpaceTimeModel→ℝ} {F : SpaceTimeModel→ℝ}
    (a : ActualNHScalarFirstJetConvergence x f F) (z : ∀ n,f n x≠0) (Z : F x≠0) :
    ActualNHScalarFirstJetConvergence x (fun n y=>(f n y)⁻¹) (fun y=>(F y)⁻¹) := by
  refine ⟨fun n=>(a.diff n).inv (z n),a.diffLimit.inv Z,a.value.inv₀ Z,?_⟩
  intro i
  simp_rw [inverse_axis_formula _ a.diffLimit Z,inverse_axis_formula _ (a.diff _) (z _)]
  exact (((a.value.inv₀ Z).pow 2).neg).mul (a.axis i)

theorem sqrt_axis_formula (f : SpaceTimeModel→ℝ) (h : DifferentiableAt ℝ f x)
    (z : 0<f x) (i : Ix4) :
    chartPartial (fun y=>Real.sqrt (f y)) x i=
      (2*Real.sqrt (f x))⁻¹*chartPartial f x i := by
  let g := fun y=>Real.sqrt (f y)
  have gd : DifferentiableAt ℝ g x := h.sqrt z.ne'
  have E : (fun y=>g y*g y)=ᶠ[𝓝 x] f :=
    (h.continuousAt.eventually (Ioi_mem_nhds z)).mono
      (fun y Y=>Real.mul_self_sqrt (show 0<f y from Y).le)
  have R := congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L (eAxis i)) E.fderiv_eq
  change fderiv ℝ (g*g) x (eAxis i)=_ at R
  rw [(gd.hasFDerivAt.mul gd.hasFDerivAt).fderiv] at R
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul] at R
  change g x*chartPartial g x i+g x*chartPartial g x i=chartPartial f x i at R
  have G : 0<2*g x := mul_pos (by norm_num) (Real.sqrt_pos.mpr z)
  change chartPartial g x i=(2*g x)⁻¹*chartPartial f x i
  rw [←div_eq_inv_mul]
  exact (eq_div_iff G.ne').mpr (by linarith only [R])

theorem sqrt {f : ℕ→SpaceTimeModel→ℝ} {F : SpaceTimeModel→ℝ}
    (a : ActualNHScalarFirstJetConvergence x f F) (z : ∀ n,0<f n x) (Z : 0<F x) :
    ActualNHScalarFirstJetConvergence x (fun n y=>Real.sqrt (f n y)) (fun y=>Real.sqrt (F y)) := by
  have A := Real.continuous_sqrt.continuousAt.tendsto.comp a.value
  refine ⟨fun n=>(a.diff n).sqrt (z n).ne',a.diffLimit.sqrt Z.ne',A,?_⟩
  intro i
  simp_rw [sqrt_axis_formula _ a.diffLimit Z,sqrt_axis_formula _ (a.diff _) (z _)]
  exact ((A.const_mul (2:ℝ)).inv₀ (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr Z).ne')).mul (a.axis i)

end ActualNHScalarFirstJetConvergence
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualNHScalarFirstJetConvergence.finSum
#print axioms EMClassification.Tod4.ActualNHScalarFirstJetConvergence.finProd
#print axioms EMClassification.Tod4.ActualNHScalarFirstJetConvergence.inv
#print axioms EMClassification.Tod4.ActualNHScalarFirstJetConvergence.sqrt
