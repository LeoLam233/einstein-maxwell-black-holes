import C30RLead14AngleFrameR3
import TOD4_GRAPH_ACTUAL_ANGLE_FIRST_GAIN

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 0 in
/-- The gain for log of the actual observer angle. The three abstract
errors in the local analytic inequality are all paid by raw written
geometry. The two curvature terms use the very same physical shape. -/
theorem c30rLead14_true_weighted_angle_log_jet
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (V : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel) (k : Ix3→Ix3→SpaceModel→ℝ)
    (e : Ix4→SpaceTimeModel) (e0 : e 0=n x)
    (es : ∀ l : Ix3,e l.succ=fderiv ℝ j x (z l))
    (O : ∀ a b,chartB G (j x) (e a) (e b)=normDFrame a b)
    (sym : ∀ a b,chartB G (j x) a b=chartB G (j x) b a)
    (unit : chartB G (j x) (V (j x)) (V (j x))= -1)
    (orient : 0< -chartB G (j x) (n x) (V (j x)))
    (A L B W R : ℝ) (A0 : 0≤A) (L0 : 0≤L) (B0 : 0≤B) (W0 : 0≤W) (R0 : 0≤R)
    (M : MetricConnectionAt G (j x))
    (nG : ∀ᶠ y in 𝓝 x,MetricConnectionAt G (j y) ∧ DifferentiableAt ℝ j y ∧
      DifferentiableAt ℝ n y ∧ DifferentiableAt ℝ V (j y))
    (jC : ContDiffAt ℝ (1+1) j x) (nC : ContDiffAt ℝ (1+1) n x)
    (vC : ContDiffAt ℝ (1+1) V (j x)) (kC : ∀ i l,DifferentiableAt ℝ (k i l) x)
    (kN : ∀ i,(fun y=>normCutPullNabla G j n y (z i))=ᶠ[𝓝 x]
      (fun y=>∑ l : Ix3,k i l y • fderiv ℝ j y (z l)))
    (split : ∀ i l,immersionSecond G j x (z i) (z l)=k i l x • n x)
    (tr : (∑ i : Ix3,k i i x)=0)
    (kS : ∀ i l,k i l x=k l i x)
    (Cod : ∀ l : Ix3,(∑ i : Ix3,fderiv ℝ (k i l) x (z i))=
      normActualHamiltonianRicci G (j x) e 0 l.succ)
    (vA : ContDiffAt ℝ 2 (actualWrittenGraphAngle G j n (V∘j)) x)
    (vNear : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ (actualWrittenGraphAngle G j n (V∘j)) y ∧
      actualWrittenGraphAngle G j n (V∘j) y≠0) :
    let f := actualWrittenGraphAngle G j n (V∘j)
    let v := f x
    let C := 1+48*R*L^2+48*A*L*B+48*A*L*W
    (∀ a b,|G (j x) a b|≤A) →
    (∀ a b,|ricci G (j x) a b|≤R) →
    actualGraphWrittenCoordinateBound (L*v) (n x) →
    (∀ i : Ix3,actualGraphWrittenCoordinateBound (L*v) (fderiv ℝ j x (z i))) →
    (∀ i : Ix3,actualGraphWrittenCoordinateBound (B*v)
      (normChartNabla G V (j x) (fderiv ℝ j x (z i)))) →
    (∀ i : Ix3,actualGraphWrittenCoordinateBound (W*v^2)
      (actualGraphAmbientObserverSecond G V (j x) (fderiv ℝ j x (z i)) (fderiv ℝ j x (z i)))) →
    let η := fun y=>Real.log (f y)
    (1/4)*(∑ i : Ix3,(fderiv ℝ η x (z i))^2) -
      ((2*C+180*C^2)+2*(21*(2*C)^2))*v^2 ≤
      ∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ η y (z i)) x (z i) := by
  intro f v C hG hRic hn htan hV₁ hV₂ η
  let P := graphWrittenPair G j n (V∘j)
  let Q : ℝ := ∑ a : Ix3,∑ b : Ix3,(k a b x)^2
  let K : M3 := fun i l=>k i l x
  let T : V3 := fun l=>chartB G (j x) (fderiv ℝ j x (z l)) (V (j x))
  let errors : V3 := fun i=> -chartB G (j x) (n x) (normCutPullNabla G j (V∘j) x (z i))
  let grad : V3 := fun i=>fderiv ℝ f x (z i)
  have Vp : 0<v := orient
  have C0 : 0≤C := by dsimp [C]; positivity
  have bR : 48*R*L^2≤C := by
    dsimp only [C]
    have b₁ : 0≤48*A*L*B := by positivity
    have b₂ : 0≤48*A*L*W := by positivity
    linarith only [b₁,b₂]
  have bB : 48*A*L*B≤C := by
    dsimp only [C]
    have b₁ : 0≤48*R*L^2 := by positivity
    have b₂ : 0≤48*A*L*W := by positivity
    linarith only [b₁,b₂]
  have bW : 48*A*L*W≤C := by
    dsimp only [C]
    have b₁ : 0≤48*R*L^2 := by positivity
    have b₂ : 0≤48*A*L*B := by positivity
    linarith only [b₁,b₂]
  obtain ⟨v1,T₂,Tb⟩ := c30rLead14_actual_observer_tangent_components G (j x) e O sym (V (j x))
    unit (by rw [e0]; exact orient)
  rw [e0] at v1 T₂ Tb
  simp_rw [es] at T₂ Tb
  have jv : ContDiffAt ℝ (1+1) (V∘j) x := vC.comp x jC
  have jd := jC.differentiableAt (by decide)
  have vd := vC.differentiableAt (by decide)
  have nd := nC.differentiableAt (by decide)
  have close : ∀ᶠ y in 𝓝 x,MetricConnectionAt G (j y)∧DifferentiableAt ℝ j y ∧
      DifferentiableAt ℝ n y∧DifferentiableAt ℝ (V∘j) y :=
    nG.mono (fun y h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.comp y h.2.1⟩)
  have N : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y∧DifferentiableAt ℝ V (j y) :=
    nG.mono (fun _ h=>⟨h.2.1,h.2.2.2⟩)
  have W₀ (i : Ix3) : normCutPullNabla G j n x (z i)=∑ l : Ix3,k i l x • fderiv ℝ j x (z l) :=
    (kN i).self_of_nhds
  have hMax : (∑ i : Ix3,immersionSecond G j x (z i) (z i))=0 := by
    simp_rw [split,←Finset.sum_smul,tr,zero_smul]
  have R' := c30rLead14_angle_codazzi_price_from_original_ricci G j n x z k (V (j x)) e e0 es
    R L v R0 L0 Vp.le hRic hn htan Tb Cod
  have H₁ (i : Ix3) : actualGraphWrittenCoordinateBound (B*v)
      (normCutPullNabla G j (V∘j) x (z i)) := by
    rw [actualGraph_observer_pull_first_same_ambient G j V x (z i) jd vd]; exact hV₁ i
  obtain ⟨Pc,Ec⟩ := c30rLead14_angle_first_prices_from_written_jets G j n (V∘j) x z k A L B v
    A0 L0 B0 Vp.le hG hn htan H₁ W₀
  have W' := c30rLead14_angle_second_price_from_ambient_maximal_trace G j n V x z A L W v
    A0 L0 W0 Vp.le M jC vC N hG hn hV₂ hMax
  have lap := actualGraph_angle_laplace_true_terms_bound G j n (V∘j) x z k C C0
    M close jC nC jv kC kN split v1
      (R'.trans (mul_le_mul_of_nonneg_right bR (by positivity)))
      (fun i=>(Pc i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right bB (Real.sqrt_nonneg Q)) (sq_nonneg v)))
      (W'.trans (mul_le_mul_of_nonneg_right bW (by positivity)))
  have r : (19/20)*Q-(2*C+180*C^2)*v^2 ≤
      (∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ f y (z i)) x (z i))/v := by
    apply (le_div_iff₀ Vp).2
    change (19/20)*Q*v-(2*C+180*C^2)*v^3≤
      -(∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ P y (z i)) x (z i)) at lap
    have same (i : Ix3) : fderiv ℝ (fun y=>fderiv ℝ f y (z i)) x (z i)=
        -fderiv ℝ (fun y=>fderiv ℝ P y (z i)) x (z i) := by
      have p : f= -P := rfl
      have E : (fun y=>fderiv ℝ f y (z i))= -(fun y=>fderiv ℝ P y (z i)) := by
        funext y
        simp only [p,fderiv_neg,_root_.neg_apply,Pi.neg_apply]
      rw [E,fderiv_neg,_root_.neg_apply]
    simp_rw [same,Finset.sum_neg_distrib]
    convert lap using 1 <;> ring
  have Tread : sq3 T=v^2-1 := by
    rw [show v= -chartB G (j x) (n x) (V (j x)) from rfl]
    simpa only [sq3,dot3,Fin.sum_univ_three,pow_two,T] using T₂
  have b16 : 16*A*L*B≤C := by
    have BB : 0≤A*L*B := by positivity
    nlinarith only [bB,BB]
  have ferr (i : Ix3) : |errors i|≤C*v^2 := by
    change |-chartB G (j x) (n x) (normCutPullNabla G j (V∘j) x (z i))|≤_
    rw [abs_neg]
    exact (Ec i).trans (mul_le_mul_of_nonneg_right b16 (sq_nonneg v))
  have ferr₂ : sq3 errors≤(2*C)^2*v^4 := by
    rw [show sq3 errors=(∑ i : Ix3,errors i*errors i) by simp only [sq3,dot3,Fin.sum_univ_three]]
    have b (i : Ix3) : errors i*errors i≤(C*v^2)^2 := by
      rw [←pow_two,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ferr i) 2
    have e := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset Ix3))=>b i)
    refine e.trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    nlinarith only [sq_nonneg (C*v^2)]
  have G' : grad= -(matrixAt K T)+errors := by
    funext i
    exact actualGraph_angle_first_from_same_frame G j n (V∘j) x z K M jd nd
      (jv.differentiableAt (by decide)) W₀ i
  have sumK : K 0 0+K 1 1+K 2 2=0 := by
    simpa only [Fin.sum_univ_three] using tr
  have gl := actualGraph_angle_log_gradient_gain K T errors grad v (2*C) v1 kS sumK Tread ferr₂ G'
  have dq : matrixSq K=Q := by simp only [matrixSq,matrixDot,K,Q,pow_two]
  rw [dq] at gl
  have Jet (i : Ix3) :=
    c30rLead14_actual_log_native_direction_second f x (z i) vA Vp vNear
  have gradient : (∑ i : Ix3,(fderiv ℝ η x (z i))^2)=sq3 (v⁻¹ • grad) := by
    rw [show sq3 (v⁻¹ • grad)=(∑ i : Ix3,(v⁻¹ • grad) i*(v⁻¹ • grad) i) by
      simp only [sq3,dot3,Fin.sum_univ_three]]
    apply Finset.sum_congr rfl
    intro i _
    rw [(Jet i).1,pow_two]
    simp only [Pi.smul_apply,smul_eq_mul,grad,div_eq_mul_inv,mul_comm v⁻¹,v]
  have trace : (∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ η y (z i)) x (z i))=
      (∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ f y (z i)) x (z i))/v-
       (∑ i : Ix3,(fderiv ℝ η x (z i))^2) := by
    calc
      _ = ∑ i : Ix3,(fderiv ℝ (fun y=>fderiv ℝ f y (z i)) x (z i)/v-
          (fderiv ℝ η x (z i))^2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(Jet i).2,(Jet i).1]
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_div]
  have G₀ : 0≤∑ i : Ix3,(fderiv ℝ η x (z i))^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  apply angle_log_laplacian Q v (21*(2*C)^2) (2*C+180*C^2) _ _ G₀
  · rw [gradient]; simpa only [mul_assoc] using gl
  · rw [trace]; exact sub_le_sub_right r _
  · positivity

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_true_weighted_angle_log_jet
