import TOD4_HORIZONTAL_CONTACT_ACTUAL_FIRST_NEAR_R2
import TOD4_HORIZONTAL_MAXWELL_DENSITY_DIVERGENCE_R4

/-! C30R contact equality: once the nonnegative solution vanishes
on a neighborhood, the same physical flux vanishes as a germ.
Thus its divergence and J vanish and the actual two horizontal
Maxwell pairs, K and c all vanish. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.PairedGeometry
open scoped Topology BigOperators
noncomputable section

def trueHorizontalScalarDerivative (q : SpaceModel→ℝ) (x : SpaceModel) : V3 :=
  fun i => fderiv ℝ q x (horizontalSpatialAxis i)

def trueHorizontalContactFlux (q N : SpaceModel→ℝ) (Z : SpaceModel→V3)
    (x : SpaceModel) : V3 :=
  (2*N x)⁻¹ • (trueHorizontalScalarDerivative q x+(2*q x) • Z x)

theorem actualHorizontalContact_zero_open_has_zero_flux
    (q N ρ : SpaceModel→ℝ) (Z : SpaceModel→V3)
    (U : Set SpaceModel) (hU : IsOpen U) (hq : ∀ x∈U,q x=0)
    (x : SpaceModel) (hx : x∈U) :
    trueHorizontalScalarDerivative q x=0 ∧
      horizontalDensitizedDivergence ρ (trueHorizontalContactFlux q N Z) x=0 := by
  have hD (y : SpaceModel) (hy : y∈U) : fderiv ℝ q y=0 := by
    have hU' : ∀ᶠ z in 𝓝 y,z∈U := hU.mem_nhds hy
    have hEq : q=ᶠ[𝓝 y] fun _=>(0:ℝ) := hU'.mono fun z hz=>hq z hz
    exact hEq.fderiv_eq.trans (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv
  have hQ (y : SpaceModel) (hy : y∈U) : trueHorizontalScalarDerivative q y=0 := by
    funext i
    simp only [trueHorizontalScalarDerivative,hD y hy,zero_apply,Pi.zero_apply]
  have hFlux (y : SpaceModel) (hy : y∈U) : trueHorizontalContactFlux q N Z y=0 := by
    rw [trueHorizontalContactFlux,hQ y hy,hq y hy,mul_zero,zero_smul,add_zero,smul_zero]
  refine ⟨hQ x hx,?_⟩
  have hU' : ∀ᶠ z in 𝓝 x,z∈U := hU.mem_nhds hx
  have hG (i : Ix3) : (fun y=>ρ y*trueHorizontalContactFlux q N Z y i) =ᶠ[𝓝 x] fun _=>(0:ℝ) :=
    hU'.mono (fun y hy=>by
      change ρ y*trueHorizontalContactFlux q N Z y i=0
      rw [hFlux y hy,Pi.zero_apply,mul_zero])
  unfold horizontalDensitizedDivergence
  have hD₀ (i : Ix3) : fderiv ℝ (fun y=>ρ y*trueHorizontalContactFlux q N Z y i) x=0 :=
    (hG i).fderiv_eq.trans (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv
  simp only [hD₀,zero_apply,Finset.sum_const_zero,zero_div]

theorem actualHorizontalContact_zero_open_fields
    (q N ρ : SpaceModel→ℝ) (Z : SpaceModel→V3)
    (U : Set SpaceModel) (hU : IsOpen U) (hq : ∀ x∈U,q x=0)
    (x : SpaceModel) (hx : x∈U)
    (m r p j b : ℝ) (X c E B E₁ B₁ : V3) (K : M3)
    (hm : 0<m) (hN : 0<N x) (hr : 0<r) (hR : r=1-(p^2+j^2)/2)
    (hMass : sq3 X+b^2≤2*m*r) (hSymm : ∀ i j,K i j=K j i)
    (hTr : K 0 0+K 1 1+K 2 2=0)
    (hQ : q x=m^2-(N x)^2)
    (hMC : m • c=B+qRaw p j E₁ B₁)
    (hZ : Z x=cross3 X c)
    (hDer : (2*N x)⁻¹ • trueHorizontalScalarDerivative q x =
      r • E+(1+m) • pRaw p j E₁ B₁+matrixAt K X+b • B+(N x/2-m^2/N x) • Z x)
    (hSource : horizontalDensitizedDivergence ρ (trueHorizontalContactFlux q N Z) x =
      -N x*contactJActual (N x) m (sq3 E₁+sq3 B₁) (matrixSq K)
        (dot3 X (cross3 E₁ B₁)) c E B (pRaw p j E₁ B₁)) :
    K=0 ∧ c=0 ∧ E₁=0 ∧ B₁=0 ∧ B=0 ∧ E=0 := by
  obtain ⟨hDiff,hDiv⟩ := actualHorizontalContact_zero_open_has_zero_flux q N ρ Z U hU hq x hx
  have hEq : m^2=(N x)^2 := by linarith only [hQ,hq x hx]
  have hP : (N x-m)*(N x+m)=0 := by linear_combination hEq.symm
  have hn : N x=m := sub_eq_zero.mp ((mul_eq_zero.mp hP).resolve_right (add_pos hN hm).ne')
  have hE : r • E = (-(1+m)) • pRaw p j E₁ B₁-matrixAt K X-b • B+(m/2) • cross3 X c := by
    have h := hDer
    rw [hDiff,hn,smul_zero,hZ] at h
    have hv : m/2-m^2/m= -(m/2) := by field_simp; norm_num
    rw [hv] at h
    funext i
    have hAt := congrFun h i
    simp only [Pi.zero_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hAt ⊢
    linear_combination -hAt
  have hZero := hSource
  rw [hDiv,hn] at hZero
  have hj := (mul_eq_zero.mp hZero.symm).resolve_left (neg_ne_zero.mpr hm.ne')
  exact contactActualFields_equality_zero m r p j b K X E B c E₁ B₁
    hm hr hR hMass hSymm hTr hMC hE hj.le

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontalContact_zero_open_has_zero_flux
#print axioms EMClassification.Tod4.actualHorizontalContact_zero_open_fields