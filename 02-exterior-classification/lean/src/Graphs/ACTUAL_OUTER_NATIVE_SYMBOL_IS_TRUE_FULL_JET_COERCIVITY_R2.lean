import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_SAME_ANNULAR_SYMBOL_POSITIVE_R4
import TOD4_GRAPH_ACTUAL_FAMILY_PHYSICAL_LINEAR_QUOTIENT_PRODUCER

open Set Filter Function Matrix
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- The actual elliptic pressure symbol on the normalized annulus is
exactly the full Appendix jet derivative, with one zero height direction.
The real original symbol and the quotient's matrix are not separate
input data. -/
theorem actualOuter_same_native_pressure_symbol_pays_full_jet_coercivity
    (F : Ix3→ActualGraphFullJet→ℝ) (b : ActualGraphFullJet)
    (γ : Matrix Ix3 Ix3 ℝ) (l σ m ℓ : ℝ) (θ : Ix3→ℝ)
    (D : ∀ i,DifferentiableAt ℝ (F i) b)
    (exactRow : ∀ (i : Ix3) (q : SpaceModel),F i (b.1,b.2.1,q)=
      actualOuterNativePressureRow γ l σ θ (fun j=>q j) i)
    (l0 : 0<l) (σ0 : 0<σ) (m0 : 0<m) (ℓ0 : 0<ℓ)
    (mB : m≤Real.sqrt γ.det*σ) (sym : ∀ i j,γ⁻¹ i j=γ⁻¹ j i)
    (room : 0<1-actualOuterNativePressureNormSquare γ l σ θ (fun j=>b.2.2 j) ∧
      1-actualOuterNativePressureNormSquare γ l σ θ (fun j=>b.2.2 j)≤1)
    (ell : ∀ v : SpaceModel,ℓ*‖v‖^2≤(fun i=>v i) ⬝ᵥ (γ⁻¹ *ᵥ (fun i=>v i))) :
    ∀ v : SpaceModel,m*ℓ*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (F i) b (0,0,endUnitAxis j)*v j)*v i := by
  intro v
  let V : ActualGraphFullJet := (0,0,v)
  let c := fun t : ℝ=>b+t • V
  have C : HasDerivAt c V 0 := by
    unfold c
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const V).const_add b
  have c0 : c 0=b := by simp [c]
  have J (i : Ix3) : HasDerivAt (F i∘c) (fderiv ℝ (F i) b V) 0 :=
    (D i).hasFDerivAt.comp_hasDerivAt_of_eq 0 C c0.symm
  have Vrow (t : ℝ) (i : Ix3) :
      F i (c t)=actualOuterNativePressureRow γ l σ θ
        ((fun j=>b.2.2 j)+t • (fun j=>v j)) i := by
    change F i (b.1+t • (0:SpaceModel),b.2.1+t • (0:ℝ),b.2.2+t • v)=_
    simp only [smul_zero,add_zero]
    rw [exactRow]
    rfl
  have S := HasDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3))
    (fun i _=>(J i).const_mul (v i))
  obtain ⟨a,Ad,Ap⟩ := actualOuter_native_annular_pressure_symbol_pays_uniform_ellipticity
    γ l σ m ℓ θ (fun j=>b.2.2 j) l0 σ0 m0 ℓ0 mB sym room ell v
  have S' : HasDerivAt (fun t : ℝ=>(fun i=>v i) ⬝ᵥ (fun i=>
      actualOuterNativePressureRow γ l σ θ ((fun j=>b.2.2 j)+t • (fun j=>v j)) i))
      (∑ i : Ix3,v i*fderiv ℝ (F i) b V) 0 := by
    simpa only [dotProduct,Function.comp_apply,Vrow] using S
  rw [←S'.unique Ad] at Ap
  have EV : V=∑ j : Ix3,v j • ((0,0,endUnitAxis j) : ActualGraphFullJet) := by
    let L : SpaceModel→ₗ[ℝ]ActualGraphFullJet :=
      (LinearMap.inr ℝ SpaceModel (ℝ×SpaceModel)).comp (LinearMap.inr ℝ ℝ SpaceModel)
    change L v=_
    calc
      _=L (∑ j : Ix3,v j • endUnitAxis j) := congrArg L (sum_smul_endUnitAxis v).symm
      _=_ := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun j _=>L.map_smul (v j) (endUnitAxis j))
  refine Ap.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [EV,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_native_pressure_symbol_pays_full_jet_coercivity
