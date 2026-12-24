import TOD2_NORM_COLLAR_ALL_NATIVE_WEIGHT_UNIFORM_R2
import TOD2_NORM_COLLAR_NATIVE_VERTICAL_WORDS_R2
import TOD2_NORM_TRUE_RAW_C_ELL_TWIST_C1

/-! Actual original C, ell and D and their relevant derivatives
on the very same graph. The constants are native scalar prices
multiplied only by the measured first slope and the factor-two
radius comparison. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4780
set_option maxHeartbeats 4600000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder
local notation "d" => normActualOrdinaryPartial
local notation "w" => normTransverseVerticalDirection

theorem norm_actual_scalar_all_plane_C1_vertical_and_horizontal
    (g:E→ℝ) (Z:ℝ) (v:X→ℝ) (x:X)
    (vr:ContDiffAt ℝ 2 v x) (gR:ContDiffAt ℝ 1 g (normPhysicalUnscaledTransverseCollar Z v (0,x)))
    (B L:ℝ) (_b0:0≤B) (l0:0≤L)
    (data:∀i:Ix3,|d g (endUnitAxis i) (normPhysicalUnscaledTransverseCollar Z v (0,x))|≤B)
    (slope:∀i:Fin 2,|fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤L) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let J := fun x:X=>P (0,x)
    ContDiffAt ℝ 1 (g∘P) (0,x) ∧ ContDiffAt ℝ 1 (g∘J) x ∧
    |fderiv ℝ (g∘P) (0,x) w|≤B ∧
    ∀i:Fin 2,|fderiv ℝ (g∘J) x (normTruePlanarEndpointAxis i)|≤(1+L)*B := by
  intro P J
  let I : X→L[ℝ]U := ContinuousLinearMap.inr ℝ ℝ X
  have q := norm_actual_physical_collar_map_is_C2 Z v (0,x) vr
  have gp : ContDiffAt ℝ 1 (g∘P) (0,x) := gR.comp (0,x) (q.of_le (by decide))
  have c : ContDiffAt ℝ 1 (g∘J) x := gp.comp x I.contDiff.contDiffAt
  have G := gR.differentiableAt (by decide)
  have p := norm_actual_physical_vert_reads_native_at g Z v (0,x) vr G
  have pB : |fderiv ℝ (g∘P) (0,x) w|≤B := by rw [p];exact data 2
  refine ⟨gp,c,pB,fun i=>?_⟩
  have D : fderiv ℝ (g∘J) x=(fderiv ℝ (g∘P) (0,x)).comp I :=
    ((gp.differentiableAt (by decide)).hasFDerivAt.comp x I.hasFDerivAt).fderiv
  rw [D,ContinuousLinearMap.comp_apply]
  have eq : I (normTruePlanarEndpointAxis i)=normTransverseHorizDirection i := by fin_cases i <;> rfl
  rw [eq]
  rw [(norm_actual_collar_lapse_ordinary_rows g Z v (0,x) vr G i).2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (data i.castSucc) (mul_le_mul (slope i) (data 2) (abs_nonneg _) l0)).trans_eq
    (by ring)

theorem norm_actual_C_ell_D_prices_convert_same_unscaled_radius
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ)
    (Z δ K L:ℝ) (z0:0<Z) (d0:0<δ) (k0:0≤K) (l0:0≤L)
    (v:X→ℝ) (amp:∀x,|v x|≤normTransverseRadius Z x/4) (x:X)
    (vr:ContDiffAt ℝ 2 v x) (slope:∀i:Fin 2,|fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤L)
    (nativeData:let y := normPhysicalUnscaledTransverseCollar Z v (0,x)
      let r := ‖y‖
      let p := normActualStationaryRawPhaseField f b h
      let c := fun y=>normActualRawPhaseC (p y)
      let ell := normActualNativeEllOfRawWords f b h
      let twistRaw := normActualNativeTwistCutWords f b h
      (∀i j:Fin 2,ContDiffAt ℝ 1 (fun y=>c y i j) y ∧
        |c y i j-normPhysicalPlanarQuarterTurn i j|≤K*r^(-δ:ℝ) ∧ |c y i j|≤K ∧
        ∀l:Ix3,|d (fun z=>c z i j) (endUnitAxis l) y|≤K*r^(-1-δ:ℝ)) ∧
      (∀i:Fin 2,ContDiffAt ℝ 1 (fun y=>ell y i) y ∧ |ell y i|≤K*r^(-1-δ:ℝ) ∧
        ∀l:Ix3,|d (fun z=>ell z i) (endUnitAxis l) y|≤K*r^(-2-δ:ℝ)) ∧
      ∀i:Ix4,ContDiffAt ℝ 1 (fun y=>twistRaw y i) y ∧ |twistRaw y i|≤K*r^(-1-δ:ℝ) ∧
        ∀l:Ix3,|d (fun z=>twistRaw z i) (endUnitAxis l) y|≤K*r^(-2-δ:ℝ)) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let R := normTransverseRadius Z x
    let p := normActualStationaryRawPhaseField f b h
    let C := fun a=>normActualRawPhaseC (p (P a))
    let L₀ := fun a=>normActualNativeEllOfRawWords f b h (P a)
    let Ω := fun a=>normActualNativeTwistCutWords f b h (P a)
    let K₀ := K*2^δ
    let K₁ := K*2^(1+δ:ℝ)
    let K₂ := K*2^(2+δ:ℝ)
    (∀i j:Fin 2,ContDiffAt ℝ 1 (fun a=>C a i j) (0,x) ∧
      |C (0,x) i j-normPhysicalPlanarQuarterTurn i j|≤K₀*R^(-δ:ℝ) ∧ |C (0,x) i j|≤K ∧
      R*|fderiv ℝ (fun a=>C a i j) (0,x) w|≤K₁*R^(-δ:ℝ) ∧
      ∀k:Fin 2,|fderiv ℝ (fun x=>C (0,x) i j) x (normTruePlanarEndpointAxis k)|≤(1+L)*K₁*R^(-1-δ:ℝ)) ∧
    (∀i:Fin 2,ContDiffAt ℝ 1 (fun a=>L₀ a i) (0,x) ∧
      |L₀ (0,x) i|≤K₁*R^(-1-δ:ℝ) ∧
      R^2*|fderiv ℝ (fun a=>L₀ a i) (0,x) w|≤K₂*R^(-δ:ℝ)) ∧
    ∀i:Ix4,ContDiffAt ℝ 1 (fun a=>Ω a i) (0,x) ∧
      |Ω (0,x) i|≤K₁*R^(-1-δ:ℝ) ∧
      R^2*|fderiv ℝ (fun a=>Ω a i) (0,x) w|≤K₂*R^(-δ:ℝ) := by
  intro P R p C L₀ Ω K₀ K₁ K₂
  let r := ‖P (0,x)‖
  obtain ⟨r0,_,_,Ecost,_⟩ := norm_actual_true_plane_native_radius_weights Z δ z0 d0 v amp x
  have PW := norm_actual_true_plane_weight_times_powers R δ r0
  have transfer (n:ℝ) (n0:0≤n) :
      K*r^(-n-δ:ℝ)≤K*2^(n+δ)*R^(-n-δ:ℝ) :=
    (mul_le_mul_of_nonneg_left (Ecost n n0) k0).trans_eq (by ring)
  have zer : K*r^(-δ:ℝ)≤K₀*R^(-δ:ℝ) := by simpa only [neg_zero,zero_sub,zero_add] using transfer 0 le_rfl
  have one : K*r^(-1-δ:ℝ)≤K₁*R^(-1-δ:ℝ) := transfer 1 (by norm_num)
  have two : K*r^(-2-δ:ℝ)≤K₂*R^(-2-δ:ℝ) := transfer 2 (by norm_num)
  have t₁ : 0≤K₁*R^(-1-δ:ℝ) := by unfold K₁;positivity
  have t₂ : 0≤K₂*R^(-2-δ:ℝ) := by unfold K₂;positivity
  have s₁ (a:ℝ) (ha:|a|≤K₁*R^(-1-δ:ℝ)) : R*|a|≤K₁*R^(-δ:ℝ) := calc
    _≤R*(K₁*R^(-1-δ:ℝ)) := mul_le_mul_of_nonneg_left ha r0.le
    _=K₁*(R*R^(-1-δ:ℝ)) := by ring
    _=_ := by rw [PW.1]
  have s₂ (a:ℝ) (ha:|a|≤K₂*R^(-2-δ:ℝ)) : R^2*|a|≤K₂*R^(-δ:ℝ) := calc
    _≤R^2*(K₂*R^(-2-δ:ℝ)) := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _=K₂*(R^2*R^(-2-δ:ℝ)) := by ring
    _=_ := by rw [PW.2.1]
  obtain ⟨cc,ee,ww⟩ := nativeData
  refine ⟨?_,?_,?_⟩
  · intro i j
    obtain ⟨a,b,c,t⟩ := cc i j
    have q := norm_actual_scalar_all_plane_C1_vertical_and_horizontal
      (fun y=>normActualRawPhaseC (p y) i j) Z v x vr a _ L t₁ l0 (fun i=>(t i).trans one) slope
    exact ⟨q.1,b.trans zer,c,s₁ _ q.2.2.1,
      fun j=>(q.2.2.2 j).trans_eq (by ring)⟩
  · intro i
    obtain ⟨a,bb,t⟩ := ee i
    have q := norm_actual_scalar_all_plane_C1_vertical_and_horizontal
      (fun y=>normActualNativeEllOfRawWords f b h y i) Z v x vr a _ L t₂ l0 (fun j=>(t j).trans two) slope
    exact ⟨q.1,bb.trans one,s₂ _ q.2.2.1⟩
  · intro i
    obtain ⟨a,bb,t⟩ := ww i
    have q := norm_actual_scalar_all_plane_C1_vertical_and_horizontal
      (fun y=>normActualNativeTwistCutWords f b h y i) Z v x vr a _ L t₂ l0 (fun j=>(t j).trans two) slope
    exact ⟨q.1,bb.trans one,s₂ _ q.2.2.1⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_scalar_all_plane_C1_vertical_and_horizontal
#print axioms EMClassification.norm_actual_C_ell_D_prices_convert_same_unscaled_radius
