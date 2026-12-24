import TOD4_GRAPH_ACTUAL_OUTER_FIRST_HEIGHT_LIMIT_R2
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Function Matrix
open scoped Topology BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- A true Cartesian coordinate of V is paid by its actual
G-raised vector: the Cauchy inequality retains the diagonal
G_ii factor, which is r⁻² on the distinguished cylinder. -/
theorem actualOuter_native_covector_coordinate_square_paid_by_same_metric
    (G : Matrix Ix3 Ix3 ℝ) (V v : Ix3→ℝ) (i : Ix3)
    (sy : ∀ a b,G a b=G b a)
    (pos : ∀ a : Ix3→ℝ,0≤a ⬝ᵥ (G *ᵥ a))
    (diag : 0<G i i) (raise : G *ᵥ v=V) :
    V i^2≤G i i*(V ⬝ᵥ v) := by
  let e : Ix3→ℝ := Pi.single i 1
  have e1 : e i=1 := by simp [e]
  have ez (j : Ix3) (J : j≠i) : e j=0 := by simp [e,J]
  have row (j : Ix3) : (G *ᵥ e) j=G j i := by
    change (∑ k : Ix3,G j k*e k)=G j i
    rw [Finset.sum_eq_single i]
    · rw [e1,mul_one]
    · intro k _ K
      rw [ez k K,mul_zero]
    · simp
  have ev (x : Ix3→ℝ) : e ⬝ᵥ x=x i := by
    unfold dotProduct
    rw [Finset.sum_eq_single i]
    · rw [e1,one_mul]
    · intro k _ K
      rw [ez k K,zero_mul]
    · simp
  have E : e ⬝ᵥ (G *ᵥ e)=G i i := (ev _).trans (row i)
  have P : e ⬝ᵥ (G *ᵥ v)=V i := (ev _).trans (congrFun raise i)
  have Q : v ⬝ᵥ (G *ᵥ e)=V i := by
    have W := congrFun raise i
    change _=_
    unfold dotProduct
    simp_rw [row,sy _ i,mul_comm (v _)]
    exact W
  have S : v ⬝ᵥ (G *ᵥ v)=V ⬝ᵥ v := by rw [raise,dotProduct_comm]
  have N := pos (G i i • v-V i • e)
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul] at N
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,P,Q,S,E] at N
  have L : 0≤G i i*(G i i*(V ⬝ᵥ v)-V i^2) := by
    convert N using 1
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right L diag)

theorem actualOuter_native_small_cylindrical_slope_has_vanishing_cartesian_scaled_slots
    {X : Type*} {l : Filter X} (r Λ : X→ℝ) (γ : X→Matrix Ix3 Ix3 ℝ)
    (V : X→Ix3→ℝ) (q : X→ℝ) (rp : ∀ᶠ x in l,0<r x)
    (L : Tendsto (fun x=>Λ x/r x) l (𝓝 1))
    (gL : Tendsto γ l (𝓝 (1:Matrix Ix3 Ix3 ℝ)))
    (qL : Tendsto q l (𝓝 0))
    (H : ∀ᶠ x in l,∀ i,V x i^2≤(γ x i i/(Λ x)^2)*q x) :
    ∀ i,Tendsto (fun x=>r x*V x i) l (𝓝 0) := by
  intro i
  have γi : Tendsto (fun x=>γ x i i) l (𝓝 1) := by
    simpa only [Matrix.one_apply_eq] using (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp gL) i)) i
  have FL := ((L.inv₀ one_ne_zero).pow 2).mul (γi.mul qL)
  have FB : ∀ᶠ x in l,(r x*V x i)^2≤((Λ x/r x)⁻¹)^2*(γ x i i*q x) := by
    filter_upwards [rp,L.eventually_ne one_ne_zero,H] with x X N Q
    have Yn : Λ x≠0 := fun y=> N (by rw [y,zero_div])
    have A := mul_le_mul_of_nonneg_left (Q i) (sq_nonneg (r x))
    convert A using 1
    · ring
    · field_simp [X.ne',Yn]
  have T : Tendsto (fun x=>(r x*V x i)^2) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [inv_one,one_pow,mul_zero] using FL)
      (Eventually.of_forall fun x=>sq_nonneg _) FB
  have Sqrt := Real.continuous_sqrt.continuousAt.tendsto.comp T
  rw [Real.sqrt_zero] at Sqrt
  unfold Function.comp at Sqrt
  simp only [Real.sqrt_sq_eq_abs] at Sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using Sqrt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_covector_coordinate_square_paid_by_same_metric
#print axioms EMClassification.Tod4.actualOuter_native_small_cylindrical_slope_has_vanishing_cartesian_scaled_slots