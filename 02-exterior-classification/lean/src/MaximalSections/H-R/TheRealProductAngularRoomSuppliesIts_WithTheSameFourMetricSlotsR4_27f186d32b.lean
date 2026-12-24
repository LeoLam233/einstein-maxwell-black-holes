import C30RTod5TheSameNativeSmoothAngularIsometryProducesItsOwnConvexRoomAreaPrimitiveR4
import Mathlib.Analysis.Normed.Operator.Basic

namespace EMClassification.Tod4
open Set Function Filter
open Tod3.Recovery
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "P₂" => ℝ × ℝ
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "ProdGram" => P₂ →L[ℝ] P₂ →L[ℝ] ℝ
local notation "EuclGram" => E₂ →L[ℝ] E₂ →L[ℝ] ℝ

def c30rTod5ReadSameProductAngle : E₂→L[ℝ]P₂ :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).prod (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)

def c30rTod5WriteSameProductAngle : P₂→L[ℝ]E₂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (knActualAngularAxis 0) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (knActualAngularAxis 1)

theorem c30rTod5_read_write_same_product_angle (v : P₂) :
    c30rTod5ReadSameProductAngle (c30rTod5WriteSameProductAngle v)=v := by
  apply Prod.ext <;>
    simp [c30rTod5ReadSameProductAngle,c30rTod5WriteSameProductAngle,knActualAngularAxis,
      PiLp.add_apply,PiLp.smul_apply]

theorem c30rTod5_write_read_same_product_angle (v : E₂) :
    c30rTod5WriteSameProductAngle (c30rTod5ReadSameProductAngle v)=v := by
  ext i
  fin_cases i <;>
    simp [c30rTod5ReadSameProductAngle,c30rTod5WriteSameProductAngle,knActualAngularAxis,
      PiLp.add_apply,PiLp.smul_apply]

private theorem productAngleExpansion (z : P₂) : z=z.1 • ((1,0):P₂)+z.2 • ((0,1):P₂) := by
  apply Prod.ext <;> simp

private theorem sameNativeConstantFrameScaling {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E→ℝ) (K : W) (z : E) (h : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun y=>f y • K) z := h.smul_const K

private theorem sameNativeFourFrameSum {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f g h k : E→W) (z : E)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℝ h z) (hk : DifferentiableAt ℝ k z) :
    DifferentiableAt ℝ (fun y=>f y+g y+h y+k y) z :=
  (((hf.add hg).add hh).add hk)

private theorem samePositiveProductGramHasPositiveDeterminant (B : ProdGram)
    (sym : ∀ v w, B v w=B w v) (pos : ∀ v,v≠0→0<B v v) :
    0<B (1,0) (1,0)*B (0,1) (0,1)-(B (1,0) (0,1))^2 := by
  let e := B (1,0) (1,0)
  let f := B (1,0) (0,1)
  let g := B (0,1) (0,1)
  have p : 0<e := pos (1,0) (by intro h; have H := congrArg Prod.fst h; norm_num at H)
  let t := -f/e
  let a : P₂ := (t,1)
  have δ : 0<B a a := pos a (by intro h; have H := congrArg Prod.snd h; norm_num [a] at H)
  have q : B a a = e*t^2+2*f*t+g := by
    conv_lhs => rw [productAngleExpansion a]
    change B (t • ((1,0):P₂)+1 • ((0,1):P₂)) (t • ((1,0):P₂)+1 • ((0,1):P₂))=_
    simp only [map_add,map_smul,one_smul,add_apply,smul_apply,smul_eq_mul,
      sym (0,1) (1,0)]
    dsimp only [e,f,g]
    ring
  have mul : 0<e*B a a := mul_pos p δ
  have det : e*B a a=e*g-f^2 := by
    rw [q]
    dsimp only [t]
    field_simp [p.ne']
    ring
  rwa [det] at mul

/-- The actual native product plane and the Euclidean model used for
integration differ only by the two written coordinate projections.
The metric is read on the same four pairs of actual tangent legs.
The chart angular velocity is exactly the original product velocity,
not an auxiliary Killing function used to obtain a potential. -/
theorem c30rTod5_the_same_physical_product_angle_and_its_actual_written_flow_produce_its_native_euclidean_area_primitive
    (V : Set P₂) (Vopen : IsOpen V) (Vconv : Convex ℝ V)
    (φ : ℝ×P₂→P₂) (γ : P₂→ProdGram)
    (φC : ∀ y∈V,∀ᶠ t : ℝ in 𝓝 0,ContDiffAt ℝ 2 φ (t,y))
    (γC : ∀ y∈V,∀ v w : P₂,DifferentiableAt ℝ (fun z=>γ z v w) y)
    (γsym : ∀ y∈V,∀ v w,γ y v w=γ y w v)
    (γpos : ∀ y∈V,∀ v,v≠0→0<γ y v v)
    (zero : ∀ y∈V,(fun z : P₂=>φ (0,z))=ᶠ[𝓝 y] id)
    (iso : ∀ y∈V,∀ v w : P₂,∀ᶠ t : ℝ in 𝓝 0,
      γ (φ (t,y)) (fderiv ℝ φ (t,y) (0,v)) (fderiv ℝ φ (t,y) (0,w))=γ y v w) :
    let S := c30rTod5ReadSameProductAngle ⁻¹' V
    ∃ R : KNActualHorizonAngularKillingRoom S,
      (∀ z∈S,
        R.E z=γ (c30rTod5ReadSameProductAngle z) (1,0) (1,0) ∧
        R.F z=γ (c30rTod5ReadSameProductAngle z) (1,0) (0,1) ∧
        R.G z=γ (c30rTod5ReadSameProductAngle z) (0,1) (0,1) ∧
        (R.u z,R.v z)=c30rTod5PhysicalChartAngularVelocity φ (c30rTod5ReadSameProductAngle z)) ∧
      ∃ A : E₂→ℝ,∀ z∈S,HasFDerivAt A (knActualHorizonRoomAreaCovector R z) z := by
  intro S
  letI : NormedSpace ℝ (E₂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedSpace ℝ EuclGram := ContinuousLinearMap.toNormedSpace
  let K := c30rTod5ReadSameProductAngle
  let J := c30rTod5WriteSameProductAngle
  let e := knActualAngularAxis
  let P : (ℝ×E₂)→L[ℝ](ℝ×P₂) :=
    (ContinuousLinearMap.fst ℝ ℝ E₂).prod (K.comp (ContinuousLinearMap.snd ℝ ℝ E₂))
  let F : ℝ×E₂→E₂ := fun z=>J (φ (P z))
  let pr (i : Fin 2) : E₂→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Fin 2=>ℝ) i
  let b (i j : Fin 2) : EuclGram := (pr i).smulRight (pr j)
  let g (i j : Fin 2) (z : E₂) := γ (K z) (K (e i)) (K (e j))
  let B (z : E₂) : EuclGram :=
    g 0 0 z • b 0 0 + g 0 1 z • b 0 1 + g 1 0 z • b 1 0 + g 1 1 z • b 1 1
  have KJ (a : P₂) : K (J a)=a := c30rTod5_read_write_same_product_angle a
  have JK (a : E₂) : J (K a)=a := c30rTod5_write_read_same_product_angle a
  have e₀ : K (e 0)=(1,0) := rfl
  have e₁ : K (e 1)=(0,1) := rfl
  have Bread (z v w : E₂) : B z v w=γ (K z) (K v) (K w) := by
    change B z v w=γ (K z) (v 0,v 1) (w 0,w 1)
    conv_rhs => rw [productAngleExpansion (v 0,v 1),productAngleExpansion (w 0,w 1)]
    simp only [B,b,g,e₀,e₁,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
      map_add,map_smul,smul_eq_mul]
    have proj (i : Fin 2) (u : E₂) : pr i u=u i := rfl
    simp only [proj]
    ring
  have Bd (z : E₂) (Z : z∈S) : DifferentiableAt ℝ B z := by
    have gd (i j : Fin 2) : DifferentiableAt ℝ (g i j) z := by
      change DifferentiableAt ℝ ((fun y=>γ y (K (e i)) (K (e j))) ∘ (K : E₂→P₂)) z
      exact (γC (K z) Z (K (e i)) (K (e j))).comp z K.differentiableAt
    have each (i j : Fin 2) : DifferentiableAt ℝ (fun a=>g i j a • b i j) z :=
      sameNativeConstantFrameScaling (E := E₂) (W := EuclGram) (g i j) (b i j) z (gd i j)
    exact sameNativeFourFrameSum (E := E₂) (W := EuclGram)
      (fun a=>g 0 0 a • b 0 0) (fun a=>g 0 1 a • b 0 1)
      (fun a=>g 1 0 a • b 1 0) (fun a=>g 1 1 a • b 1 1) z
      (each 0 0) (each 0 1) (each 1 0) (each 1 1)
  have FC (t : ℝ) (z : E₂) (D : ContDiffAt ℝ 2 φ (t,K z)) : ContDiffAt ℝ 2 F (t,z) := by
    have H : ContDiffAt ℝ 2 (φ ∘ (P : ℝ×E₂→ℝ×P₂)) (t,z) :=
      D.comp (t,z) P.contDiff.contDiffAt
    exact J.contDiff.contDiffAt.comp (t,z) H
  have derivative (t : ℝ) (z : E₂) (D : ContDiffAt ℝ 2 φ (t,K z)) (s : ℝ) (v : E₂) :
      fderiv ℝ F (t,z) (s,v)=J (fderiv ℝ φ (t,K z) (s,K v)) := by
    have D₁ : HasFDerivAt φ (fderiv ℝ φ (t,K z)) (t,K z) :=
      (D.differentiableAt (by norm_num)).hasFDerivAt
    have D₂ : HasFDerivAt F (J.comp ((fderiv ℝ φ (t,K z)).comp P)) (t,z) :=
      J.hasFDerivAt.comp (t,z) (D₁.comp (t,z) P.hasFDerivAt)
    rw [D₂.fderiv]
    rfl
  have F₀ (z : E₂) (Z : z∈S) : (fun y : E₂=>F (0,y))=ᶠ[𝓝 z] id := by
    have Kc : Tendsto (K : E₂→P₂) (𝓝 z) (𝓝 (K z)) := K.continuous.continuousAt
    filter_upwards [(zero (K z) Z).comp_tendsto Kc] with y hy
    change φ (0,K y)=K y at hy
    change J (φ (0,K y))=y
    rw [hy,JK y]
  have phys (z : E₂) (Z : z∈S) (v w : E₂) : ∀ᶠ t : ℝ in 𝓝 0,
      B (F (t,z)) (fderiv ℝ F (t,z) (0,v)) (fderiv ℝ F (t,z) (0,w))=B z v w := by
    filter_upwards [φC (K z) Z,iso (K z) Z (K v) (K w)] with t hC hG
    have slot : P (t,z)=(t,K z) := rfl
    rw [Bread,Bread,derivative t z hC 0 v,derivative t z hC 0 w]
    simpa only [F,slot,KJ] using hG
  have determinant (z : E₂) (Z : z∈S) :
      0<B z (c30rTod5ExactAngularAxis 0) (c30rTod5ExactAngularAxis 0) *
        B z (c30rTod5ExactAngularAxis 1) (c30rTod5ExactAngularAxis 1) -
        (B z (c30rTod5ExactAngularAxis 0) (c30rTod5ExactAngularAxis 1))^2 := by
    change 0<B z (e 0) (e 0)*B z (e 1) (e 1)-(B z (e 0) (e 1))^2
    simp only [Bread,e₀,e₁]
    exact samePositiveProductGramHasPositiveDeterminant (γ (K z)) (γsym (K z) Z) (γpos (K z) Z)
  obtain ⟨R,read,primitive⟩ :=
    c30rTod5_the_same_actual_smooth_angular_isometry_builds_its_own_native_killing_room_and_area_primitive
      S (Vopen.preimage K.continuous) (Vconv.linear_preimage K.toLinearMap) F B
      (fun z Z=>FC 0 z (φC (K z) Z).self_of_nhds) Bd
      (fun z Z v w=>by rw [Bread,Bread];exact γsym (K z) Z (K v) (K w))
      determinant F₀ phys
  refine ⟨R,?_,primitive⟩
  intro z Z
  obtain ⟨E,F₀,G,v⟩ := read z
  refine ⟨E.trans ?_,F₀.trans ?_,G.trans ?_,?_⟩
  · simpa only [c30rTod5ExactAngularAxis] using (Bread z (e 0) (e 0)).trans (by rw [e₀])
  · simpa only [c30rTod5ExactAngularAxis] using (Bread z (e 0) (e 1)).trans (by rw [e₀,e₁])
  · simpa only [c30rTod5ExactAngularAxis] using (Bread z (e 1) (e 1)).trans (by rw [e₁])
  · have written : (R.u z,R.v z)=K (c30rTod5PhysicalChartAngularVelocity F z) := v
    -- The equality of velocities is needed exactly on the actual room.
    -- Outside the physical room no analytic comparison of the flows is asserted.
    rw [written]
    change K (fderiv ℝ F (0,z) (1,0))=fderiv ℝ φ (0,K z) (1,0)
    rw [derivative 0 z (φC (K z) Z).self_of_nhds 1 0,KJ,map_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_product_angle_and_its_actual_written_flow_produce_its_native_euclidean_area_primitive