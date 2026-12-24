import TOD2_NORM_ACTUAL_FINAL_RADIAL_BY_PARTS_R2
import TOD2_NORM_SAME_PLANE_D_R5

/-! Final §2 whole-plane upper price on the actual transverse
data. The cutoffs disappear by the proved square flux, and
the nonlinear terms are charged to the existing A,D,G and
weighted lapse energies, not to a new bound on ∂²f. -/
namespace EMClassification
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 4220
set_option maxHeartbeats 2000000

theorem norm_original_final_Stokes_integrated_price
    (f : NormPlane→ℝ) (Y A Jv ℓ : NormPlane→NormPlane)
    (D G S : NormPlane→ℝ) (Z δ K : ℝ) (hZ : 0<Z) (hδ : 0<δ) (hK : 1≤K)
    (df : Differentiable ℝ f) (dY : Differentiable ℝ Y)
    (cA : Continuous A) (cD : Continuous D) (cG : Continuous G)
    (cJ : Continuous Jv) (cℓ : Continuous ℓ) (fpos : ∀x,0≤f x)
    (hA : Integrable (fun x=>(‖A x‖/normTransverseRadius Z x)^2))
    (hD : Integrable (fun x=>(D x)^2)) (hG : Integrable (fun x=>(G x)^2))
    (hP : Integrable (fun x=>f x*normTransverseWeight Z δ x))
    (hS : Integrable S) (hY : Integrable (fun x=>f x*normDiv Y x))
    (size₁ : ∀x,‖Jv x‖≤K/(normTransverseRadius Z x))
    (size₂ : ∀x,‖Y x‖≤K/(normTransverseRadius Z x))
    (size₃ : ∀x,‖ℓ x‖≤K*(normTransverseRadius Z x)^(-1-δ:ℝ))
    (row : ∀x,S x=normDot (normGrad f x) (Y x)+
      (D x*normDot (Jv x) (A x)-G x*normDot (Y x) (A x)+f x*normDot (Jv x) (ℓ x)))
    (C : ℝ) (hC : 0≤C)
    (tail : let W := fun x=>f x • Y x
      ∀r:ℝ,1≤r→∀u∈Icc (-r) r,
        |(W (r,u)).1|≤C*r^(-1-δ:ℝ) ∧ |(W (-r,u)).1|≤C*r^(-1-δ:ℝ) ∧
        |(W (u,r)).2|≤C*r^(-1-δ:ℝ) ∧ |(W (u,-r)).2|≤C*r^(-1-δ:ℝ)) :
    |∫x,f x*normDiv Y x|≤|∫x,S x|+
      K^2*(2*(∫x,(‖A x‖/normTransverseRadius Z x)^2)+
        (∫x,(D x)^2)+(∫x,(G x)^2)+2*(∫x,f x*normTransverseWeight Z δ x)) := by
  let a := fun x=>‖A x‖/normTransverseRadius Z x
  let Err := fun x=>D x*normDot (Jv x) (A x)-G x*normDot (Y x) (A x)+
    f x*normDot (Jv x) (ℓ x)
  let B := fun x=>K^2*(2*(a x)^2+(D x)^2+(G x)^2+2*(f x*normTransverseWeight Z δ x))
  have k0 : 0≤K := by linarith
  have dc {P Q : NormPlane→NormPlane} (hP : Continuous P) (hQ : Continuous Q) :
      Continuous (fun x=>normDot (P x) (Q x)) := by
    unfold normDot
    fun_prop
  have cErr : Continuous Err := ((cD.mul (dc cJ cA)).sub (cG.mul (dc dY.continuous cA))).add
    (df.continuous.mul (dc cJ cℓ))
  have pErr (x : NormPlane) : |Err x|≤B x := by
    let R := normTransverseRadius Z x
    have rad : 0<R := norm_transverse_radius_positive Z hZ x
    have g (P : NormPlane) (hP : ‖P‖≤K/R) : |normDot P (A x)|≤2*K*a x := by
      exact (norm_planeDot_sup_price P (A x)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num)) (norm_nonneg _)).trans_eq
          (by dsimp [a,R];ring))
    have l : |normDot (Jv x) (ℓ x)|≤2*K^2*normTransverseWeight Z δ x := by
      refine (norm_planeDot_sup_price _ _).trans ?_
      have M := mul_le_mul (size₁ x) (size₃ x) (norm_nonneg _) (div_nonneg k0 rad.le)
      have M' := mul_le_mul_of_nonneg_left M (by norm_num : (0:ℝ)≤2)
      calc
        2*‖Jv x‖*‖ℓ x‖=2*(‖Jv x‖*‖ℓ x‖) := by ring
        _≤2*((K/R)*(K*R^(-1-δ:ℝ))) := M'
        _=2*K^2*normTransverseWeight Z δ x := by
          change _=2*K^2*R^(-2-δ:ℝ)
          rw [show 2*(K/R*(K*R^(-1-δ:ℝ)))=(2*K^2)*(R⁻¹*R^(-1-δ:ℝ)) by ring,
            ←Real.rpow_neg_one,←Real.rpow_add rad]
          congr 2
          ring
    have D₀ : |D x*normDot (Jv x) (A x)|≤2*K*a x*|D x| := by
      rw [abs_mul,mul_comm |D x|]
      exact mul_le_mul_of_nonneg_right (g _ (size₁ x)) (abs_nonneg _)
    have G₀ : |G x*normDot (Y x) (A x)|≤2*K*a x*|G x| := by
      rw [abs_mul,mul_comm |G x|]
      exact mul_le_mul_of_nonneg_right (g _ (size₂ x)) (abs_nonneg _)
    have f₀ : |f x*normDot (Jv x) (ℓ x)|≤f x*(2*K^2*normTransverseWeight Z δ x) := by
      rw [abs_mul,abs_of_nonneg (fpos x)]
      exact mul_le_mul_of_nonneg_left l (fpos x)
    have a0 : 0≤a x := div_nonneg (norm_nonneg _) rad.le
    have k2 : K≤K^2 := by nlinarith only [mul_le_mul_of_nonneg_right hK k0]
    have KD := mul_le_mul_of_nonneg_right k2 (by positivity : 0≤2*a x*|D x|)
    have KG := mul_le_mul_of_nonneg_right k2 (by positivity : 0≤2*a x*|G x|)
    have D' := mul_nonneg (sq_nonneg K) (sq_nonneg (a x-|D x|))
    have G' := mul_nonneg (sq_nonneg K) (sq_nonneg (a x-|G x|))
    have h := (abs_add_le (D x*normDot (Jv x) (A x)-G x*normDot (Y x) (A x))
      (f x*normDot (Jv x) (ℓ x))).trans
      (add_le_add (abs_sub (D x*normDot (Jv x) (A x)) (G x*normDot (Y x) (A x))) le_rfl)
    unfold Err B
    rw [←sq_abs (D x),←sq_abs (G x)]
    nlinarith only [D₀,G₀,f₀,KD,KG,D',G',h]
  have hB : Integrable B := ((((hA.const_mul 2).add hD).add hG).add (hP.const_mul 2)).const_mul _
  have hE : Integrable Err := hB.mono' cErr.aestronglyMeasurable (Eventually.of_forall fun x=>by
    simpa only [Real.norm_eq_abs] using pErr x)
  have V : (fun x=>normDot (normGrad f x) (Y x))=fun x=>S x-Err x := funext (fun x=>by
    linarith only [row x])
  have hV : Integrable (fun x=>normDot (normGrad f x) (Y x)) := V.symm ▸ hS.sub hE
  have J := norm_original_final_whole_plane_radial_green f Y df dY hV hY δ C hδ hC tail
  rw [V,integral_sub hS hE] at J
  have hE' : |∫x,Err x|≤∫x,B x := by
    refine ((show |∫x,Err x|≤∫x,|Err x| by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm Err)).trans
      (integral_mono hE.abs hB pErr)
  rw [J,abs_neg]
  refine (abs_sub _ _).trans ((add_le_add le_rfl hE').trans_eq ?_)
  have e₁ := integral_add (((hA.const_mul 2).add hD).add hG) (hP.const_mul 2)
  have e₂ := integral_add ((hA.const_mul 2).add hD) hG
  have e₃ := integral_add (hA.const_mul 2) hD
  have e₄ := integral_const_mul (μ:=volume) (2:ℝ) (fun x : NormPlane=>(‖A x‖/normTransverseRadius Z x)^2)
  have e₅ := integral_const_mul (μ:=volume) (2:ℝ) (fun x : NormPlane=>f x*normTransverseWeight Z δ x)
  simp only [Pi.add_apply] at e₁ e₂ e₃
  dsimp only [B,a]
  rw [integral_const_mul,e₁,e₂,e₃,e₄,e₅]

end
end EMClassification
#print axioms EMClassification.norm_original_final_Stokes_integrated_price

