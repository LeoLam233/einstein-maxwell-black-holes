import TOD4_GRAPH_APPENDIX_DENSE_SAME_DIRECTIONAL_LIMIT_R2
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Turn the genuine coordinatewise derivatives of the original
graph into a full remainder. These are the original three axis
segments, and every intermediate point stays in the same open box. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_line_partial_secant_price
    (u : SpaceModel→ℝ) (V : SpaceModel→ℝ) (Ω : Set SpaceModel)
    (x e : SpaceModel) (a v M : ℝ)
    (hline : ∀ t∈Icc (0:ℝ) 1,x+(t*a) • e∈Ω)
    (hpart : ∀ y∈Ω,HasDerivAt (fun s : ℝ=>u (y+s • e)) (V y) 0)
    (hmod : ∀ t∈Icc (0:ℝ) 1,|V (x+(t*a) • e)-v|≤M) :
    |(u (x+a • e)-u x)-a*v|≤|a| *M := by
  let z := fun t : ℝ=>x+(t*a) • e
  let f := u ∘ z
  have D (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt f (V (z t)*a) t := by
    let g := fun s : ℝ=>(s-t)*a
    have hg : HasDerivAt g a t := by
      have h := ((hasDerivAt_id' t).sub_const t).mul_const a
      simpa only [g,id_eq,one_mul] using h
    have e₀ : g t=0 := by simp [g]
    have hw : HasDerivAt (fun s : ℝ=>u (z t+s • e)) (V (z t)) (g t) := by
      rw [e₀]
      exact hpart (z t) (hline t ht)
    convert hw.comp t hg using 1
    funext s
    change u (x+(s*a) • e)=u ((x+(t*a) • e)+(g s) • e)
    rw [add_assoc,←add_smul]
    congr 2
    unfold g
    ring
  obtain ⟨t,ht,hD⟩ := exists_deriv_eq_slope f zero_lt_one
    (fun s hs=>(D s hs).continuousAt.continuousWithinAt)
    (fun s hs=>(D s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
  rw [(D t (Ioo_subset_Icc_self ht)).deriv,sub_zero,div_one] at hD
  have e₀ : f 0=u x := by simp [f,z]
  have e₁ : f 1=u (x+a • e) := by simp [f,z]
  rw [e₀,e₁] at hD
  rw [←hD,show V (z t)*a-a*v=a*(V (z t)-v) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (hmod t (Ioo_subset_Icc_self ht)) (abs_nonneg _)

theorem actualGraph_coordinate_tangent_remainder_price
    (u : SpaceModel→ℝ) (V : SpaceModel→Ix3→ℝ) (x d : SpaceModel) (R C α : ℝ)
    (hC : 0≤C) (hα : 0≤α) (hd : 3*‖d‖<R)
    (hpart : ∀ y∈ball x R,∀ i : Ix3,
      HasDerivAt (fun s : ℝ=>u (y+s • endUnitAxis i)) (V y i) 0)
    (hmod : ∀ y∈ball x R,∀ i : Ix3,|V y i-V x i|≤C*‖y-x‖^α) :
    |(u (x+d)-u x)-(∑ i : Ix3,d i*V x i)|≤3*‖d‖*(C*(3*‖d‖)^α) := by
  let a := d 0 • endUnitAxis (0:Ix3)
  let b := d 1 • endUnitAxis (1:Ix3)
  let c := d 2 • endUnitAxis (2:Ix3)
  let Q := fun k : Fin 3=>if k=0 then x else if k=1 then x+a else x+a+b
  have axis (i : Ix3) : ‖endUnitAxis i‖=1 := by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one i
  have yA (i : Ix3) : ‖d i • endUnitAxis i‖≤‖d‖ := by
    rw [norm_smul,axis,mul_one]
    exact PiLp.norm_apply_le d i
  have step (i : Ix3) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖(t*d i) • endUnitAxis i‖≤‖d‖ := by
    rw [←smul_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa only [one_mul] using yA i)
  have node (i : Ix3) : ‖Q i-x‖≤2*‖d‖ := by
    fin_cases i
    · change ‖Q 0-x‖≤_
      simp only [Q,ite_true,sub_self,norm_zero]
      positivity
    · change ‖Q 1-x‖≤_
      simp only [Q,show (1:Ix3)≠0 by decide,ite_false,ite_true,add_sub_cancel_left]
      exact (yA 0).trans (by linarith only [norm_nonneg d])
    · change ‖Q 2-x‖≤_
      simp only [Q,show (2:Ix3)≠0 by decide,show (2:Ix3)≠1 by decide,ite_false,
        show x+a+b-x=a+b by abel]
      exact (norm_add_le a b).trans (by linarith only [yA 0,yA 1])
  have all (i : Ix3) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖Q i+(t*d i) • endUnitAxis i-x‖≤3*‖d‖ := by
    rw [show Q i+(t*d i) • endUnitAxis i-x=(Q i-x)+(t*d i) • endUnitAxis i by abel]
    exact (norm_add_le _ _).trans (by linarith only [node i,step i t ht])
  let f := fun i : Ix3=>(u (Q i+d i • endUnitAxis i)-u (Q i))-d i*V x i
  have H (i : Ix3) : |f i|≤|d i| *(C*(3*‖d‖)^α) :=
    actualGraph_line_partial_secant_price u (fun y=>V y i) (ball x R)
      (Q i) (endUnitAxis i) (d i) (V x i) (C*(3*‖d‖)^α)
      (fun t ht=>by rw [mem_ball,dist_eq_norm]; exact (all i t ht).trans_lt hd)
      (fun y hy=>hpart y hy i)
      (fun t ht=>(hmod _ (by rw [mem_ball,dist_eq_norm]; exact (all i t ht).trans_lt hd) i).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (all i t ht) hα) hC))
  have E : a+b+c=d := by
    simpa only [a,b,c,Fin.sum_univ_three,add_assoc] using sum_smul_endUnitAxis d
  have F : (∑ i : Ix3,f i)=(u (x+d)-u x)-(∑ i : Ix3,d i*V x i) := by
    have q₀ : Q 0=x := by simp [Q]
    have q₁ : Q 1=x+a := by simp [Q]
    have q₂ : Q 2=x+a+b := by simp [Q]
    simp only [Fin.sum_univ_three,f,q₀,q₁,q₂]
    change (u (x+a)-u x-d 0*V x 0)+(u (x+a+b)-u (x+a)-d 1*V x 1)+
      (u (x+a+b+c)-u (x+a+b)-d 2*V x 2)=_
    rw [show x+a+b+c=x+d by rw [←E]; abel]
    ring
  rw [←F]
  calc
    _ ≤ ∑ i : Ix3,|f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Ix3,‖d‖*(C*(3*‖d‖)^α) := Finset.sum_le_sum (fun i _=>
      (H i).trans (mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d i) (by positivity)))
    _ = _ := by simp; ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_line_partial_secant_price
#print axioms EMClassification.Tod4.actualGraph_coordinate_tangent_remainder_price
