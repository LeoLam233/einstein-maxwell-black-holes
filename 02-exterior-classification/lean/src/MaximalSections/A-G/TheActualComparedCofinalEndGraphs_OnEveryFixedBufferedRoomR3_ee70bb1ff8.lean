import C30RTod5TheActualTrappedCofinalGraphsGiveOneVanishingPhysicalHeightOnEveryDeepCorotatingRatioAnnulusR2
import TOD4_TOD5_GRAPH_ACTUAL_EACH_COROTATING_STRIP_SMOOTHLY_REGRAPHS_SAME_BOUNDED_HEIGHT_R3
import TOD4_TOD5_GRAPH_ACTUAL_POSITIVE_LAPSE_PAYS_COROTATING_VERTICAL_ROOT_DERIVATIVE

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- In each unchanged buffered ratio room the genuine old comparison
bounds the height at *all* angles visited by a short rotating vertical.
On a contact the derivative is positive by the physical stationary
lapse and the future timelike rotating column. No monotonicity of the
conormal away from its graph is supposed. The resulting smooth
regraph and its uniform vanishing height belong to the same cut. -/
theorem c30rTod5_the_true_cofinal_traps_and_their_actual_future_corotating_lines_produce_uniformly_vanishing_smooth_regraphs
    {J I A E : Type*} {X : J→Type*} [∀ j,TopologicalSpace (X j)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Filter J) (e : J→ℝ) (eT : Tendsto e F (𝓝 0))
    (U BLower BUpper : ∀ j,X j→ℝ)
    (K : ∀ j,Set (X j)) (point : ∀ j,I→A→X j)
    (radius scaledHeight : J→I→A→ℝ)
    (B L p r₀ c : ℝ) (B₀ : 0≤B) (L₀ : 0≤L) (p₀ : 0<p) (p₁ : p<1)
    (r₀p : 0<r₀) (c₀ : 0<c)
    (ready : ∀ᶠ j in F,0<e j ∧ e j≤1 ∧
      IsCompact (K j) ∧ ContinuousOn (U j) (K j) ∧
      ContinuousOn (BLower j) (K j) ∧ ContinuousOn (BUpper j) (K j) ∧
      (∀ x∈K j,x∈frontier (K j)→BLower j x≤U j x ∧ U j x≤BUpper j x) ∧
      (∀ x∈interior (K j),Nonempty (C30RTod5OnePhysicalTwoBarrierRoom (U j) (BLower j) (BUpper j) x)) ∧
      ∀ i a,let x := point j i a
        let r := e j*radius j i a
        x∈K j ∧ c≤radius j i a ∧ scaledHeight j i a=e j*U j x ∧
        BUpper j x=B+L*(r^(-p)-r₀^(-p)) ∧
        BLower j x= -(B+L*(r^(-p)-r₀^(-p))))
    (V : J→I→Set E) (Vo : ∀ j i,IsOpen (V j i))
    (h : J→I→E→ℝ) (Q : J→I→E×ℝ→E) (mark : J→I→E×ℝ→A)
    (τ : ℝ) (τp : 0<τ)
    (reads : ∀ᶠ j in F,∀ i x,x∈V j i→∀ t∈Icc (-(2*τ)) (2*τ),
      h j i (Q j i (x,t))=scaledHeight j i (mark j i (x,t)))
    (regular : ∀ᶠ j in F,∀ i,
      ContDiffOn ℝ ∞ (fun z : E×ℝ=>z.2-h j i (Q j i (z.1,τ*z.2))/τ)
        (V j i ×ˢ Ioo (-3:ℝ) 3))
    (vertical : ∀ᶠ j in F,∀ i x,x∈V j i→∀ t∈Ioo (-2:ℝ) 2,
      t=h j i (Q j i (x,τ*t))/τ→
      let u := fun y=>h j i y/τ
      let jx := fun z=>Q j i (x,τ*z)
      ∃ (G : (ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ) (n : ℝ×E) (w : E),
        HasDerivAt jx w t ∧ DifferentiableAt ℝ u (jx t) ∧
        (∀ v : E,G n (fderiv ℝ u (jx t) v,v)=0) ∧
        G n (1,0)<0 ∧ G n (1,w)<0) :
    ∃ m : J→ℝ,Tendsto m F (𝓝 0) ∧
      ∀ᶠ j in F,∀ i,∃ v : E→ℝ,ContDiffOn ℝ ∞ v (V j i) ∧
        ∀ x∈V j i,|v x|≤m j ∧
          v x∈Ioo (-(2*τ)) (2*τ) ∧ v x=h j i (Q j i (x,v x)) ∧
          ∀ t∈Icc (-(2*τ)) (2*τ),t=h j i (Q j i (x,t))→t=v x := by
  obtain ⟨m,mT,small⟩ :=
    c30rTod5_the_same_retained_rim_barriers_buy_a_common_vanishing_scaled_height_for_all_actual_cofinal_graph_representatives
      F e eT U BLower BUpper K point radius scaledHeight B L p r₀ c B₀ L₀ p₀ p₁ r₀p c₀ ready
  refine ⟨m,mT,?_⟩
  have size : ∀ᶠ j in F,m j<τ := mT.eventually (Iio_mem_nhds τp)
  filter_upwards [small,reads,regular,vertical,size] with j S Rd Reg Ver Size
  intro i
  let u := fun y=>h j i y/τ
  let q := fun z : E×ℝ=>Q j i (z.1,τ*z.2)
  have mulI (t : ℝ) (T : t∈Icc (-2:ℝ) 2) : τ*t∈Icc (-(2*τ)) (2*τ) := by
    constructor
    · have L := mul_le_mul_of_nonneg_left T.1 τp.le
      linarith only [L]
    · have L := mul_le_mul_of_nonneg_left T.2 τp.le
      linarith only [L]
  have Bnd (x : E) (X : x∈V j i) (t : ℝ) (T : t∈Icc (-2:ℝ) 2) :
      |h j i (q (x,t))|≤m j := by
    change |h j i (Q j i (x,τ*t))|≤m j
    rw [Rd i x X (τ*t) (mulI t T)]
    exact S i (mark j i (x,τ*t))
  have UB (x : E) (X : x∈V j i) (t : ℝ) (T : t∈Icc (-2:ℝ) 2) :
      |u (q (x,t))|≤1 := by
    change |h j i (q (x,t))/τ|≤1
    rw [abs_div,abs_of_pos τp,div_le_iff₀ τp,one_mul]
    exact (Bnd x X t T).trans Size.le
  have DP (x : E) (X : x∈V j i) (t : ℝ) (T : t∈Ioo (-2:ℝ) 2) (root : t=u (q (x,t))) :
      0<fderiv ℝ (fun z : E×ℝ=>z.2-u (q z)) (x,t) (0,1) := by
    obtain ⟨G,n,w,Jw,Hd,ann,lapse,future⟩ := Ver i x X t T root
    have derivative := actualGraph_same_positive_stationary_lapse_pays_true_corotating_root_vertical_derivative
      u (fun s=>q (x,s)) t w Jw Hd G n ann lapse future
    let f : E×ℝ→ℝ := fun z=>z.2-u (q z)
    let v : ℝ→L[ℝ](E×ℝ) := ContinuousLinearMap.inr ℝ E ℝ
    have Z : (x,t)∈V j i ×ˢ Ioo (-3:ℝ) 3 :=
      ⟨X,by constructor <;> linarith only [T.1,T.2]⟩
    have dF : DifferentiableAt ℝ f (x,t) :=
      ((Reg i).contDiffAt (((Vo j i).prod isOpen_Ioo).mem_nhds Z)).differentiableAt (by simp)
    have dL : HasFDerivAt (fun s : ℝ=>(x,s)) v t := by
      have D : HasFDerivAt (fun s : ℝ=>(x,0)+v s) v t := v.hasFDerivAt.const_add (x,0)
      exact D.congr_of_eventuallyEq (Eventually.of_forall (fun y=>by
        change (x,y)=(x,0)+(0,y)
        simp))
    have H := (dF.hasFDerivAt.comp t dL).hasDerivAt
    have C : deriv (fun s=>s-u (q (x,s))) t=fderiv ℝ f (x,t) (0,1) := H.deriv
    rw [←C,derivative.2.deriv]
    exact derivative.1
  obtain ⟨v₀,smooth,root⟩ := actualGraph_same_bounded_stationary_height_smoothly_regraphs_on_corotating_strip
    u q (V j i) (Vo j i) 1 zero_le_one (by convert Reg i using 1 <;> norm_num)
      (by convert UB using 1 <;> norm_num) (by convert DP using 1 <;> norm_num)
  let v : E→ℝ := fun x=>τ*v₀ x
  refine ⟨v,contDiffOn_const.mul smooth,?_⟩
  intro x X
  obtain ⟨Sx,E₀,uni⟩ := root x X
  have Bx : v₀ x∈Icc (-2:ℝ) 2 := by
    have Q : v₀ x∈Ioo (-2:ℝ) 2 := by convert Sx using 1 <;> norm_num
    exact ⟨Q.1.le,Q.2.le⟩
  have rootV : v x=h j i (Q j i (x,v x)) :=
    (mul_comm τ (v₀ x)).trans ((eq_div_iff τp.ne').mp E₀)
  refine ⟨?_,?_,rootV,?_⟩
  · rw [rootV]
    exact Bnd x X (v₀ x) Bx
  · have S' : v₀ x∈Ioo (-2:ℝ) 2 := by convert Sx using 1 <;> norm_num
    have lo := mul_lt_mul_of_pos_left S'.1 τp
    have hi := mul_lt_mul_of_pos_left S'.2 τp
    change -(2*τ)<τ*v₀ x ∧ τ*v₀ x<2*τ
    constructor
    · linarith only [lo]
    · linarith only [hi]
  · intro t T C
    let a := t/τ
    have E : τ*a=t := by dsimp only [a];field_simp [τp.ne']
    have aI : a∈Icc (-(1+1):ℝ) (1+1) := by
      constructor
      · exact (le_div_iff₀ τp).mpr (by linarith only [T.1])
      · exact (div_le_iff₀ τp).mpr (by linarith only [T.2])
    have eq : a=u (q (x,a)) := by
      change t/τ=h j i (Q j i (x,τ*a))/τ
      rw [E]
      exact congrArg (fun s : ℝ=>s/τ) C
    have vE := congrArg (fun z : ℝ=>τ*z) (uni a aI eq)
    exact E.symm.trans vE

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_cofinal_traps_and_their_actual_future_corotating_lines_produce_uniformly_vanishing_smooth_regraphs