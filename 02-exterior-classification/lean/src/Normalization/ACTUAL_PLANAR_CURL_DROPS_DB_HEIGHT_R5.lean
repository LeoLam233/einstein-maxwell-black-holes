import TOD2_NORM_ACTUAL_TILTED_CARTESIAN_FRAME_COHERENCE_R4
import TOD2_NORM_ACTUAL_DKILLING_ADAPTED_FRAME_ROWS_R3

/-! The true spatial db on the actual horizontal pair is the
planar curl of the actual tilt A plus its two w derivative
terms. Differentiation of B and the height Hessian cancel. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4850
set_option maxHeartbeats 4650000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder
local notation "D" => normActualOrdinaryPartial

theorem norm_actual_raw_horizontal_db_drops_B_derivatives
    (b:E→Ix3→ℝ) (z:E) (hb:∀i,DifferentiableAt ℝ (fun y=>b y i) z)
    (B₀:b z (2:Ix3)≠0) :
    let B := fun y=>b y (2:Ix3)
    let q := normActualTransverseShiftRatio b
    let S := normTransverseActualHorizontal (b z)
    normOriginalSpatialPair (fun i j=>normStationaryActualShiftCurl b z i j) (S 0) (S 1)=
      B z*(D (fun y=>q y 1) (endUnitAxis 0) z-D (fun y=>q y 0) (endUnitAxis 1) z-
      q z 0*D (fun y=>q y 1) (endUnitAxis 2) z+q z 1*D (fun y=>q y 0) (endUnitAxis 2) z) := by
  intro B q S
  have hB : DifferentiableAt ℝ B z := hb 2
  have hq (i:Fin 2) : DifferentiableAt ℝ (fun y=>q y i) z := by
    have dᵢ : DifferentiableAt ℝ (fun y:E=>b y i.castSucc) z := hb i.castSucc
    change DifferentiableAt ℝ (fun y=>b y i.castSucc/B y) z
    simp only [div_eq_mul_inv]
    exact dᵢ.mul (hB.inv B₀)
  have near : ∀ᶠ y in 𝓝 z,B y≠0 := hB.continuousAt.eventually_ne B₀
  have dw (i:Fin 2) (j:Ix3) : D (fun y=>b y i.castSucc) (endUnitAxis j) z=
      D B (endUnitAxis j) z*q z i+B z*D (fun y=>q y i) (endUnitAxis j) z := by
    have germ : (fun y=>b y i.castSucc)=ᶠ[𝓝 z] (fun y=>B y*q y i) := by
      filter_upwards [near] with y hy
      change b y i.castSucc=B y*(b y i.castSucc/B y)
      field_simp
    have read := congrArg (fun L:E→L[ℝ]ℝ=>L (endUnitAxis j)) germ.fderiv_eq
    change D (fun y=>b y i.castSucc) (endUnitAxis j) z = D (fun y=>B y*q y i) (endUnitAxis j) z at read
    have d := congrArg (fun L:E→L[ℝ]ℝ=>L (endUnitAxis j)) (fderiv_fun_mul hB (hq i))
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul] at d
    exact read.trans (d.trans (by unfold normActualOrdinaryPartial;ring))
  have i₀ : (0:Fin 2).castSucc=(0:Ix3) := rfl
  have i₁ : (1:Fin 2).castSucc=(1:Ix3) := rfl
  have d₀ (j:Ix3) := dw 0 j
  have d₁ (j:Ix3) := dw 1 j
  simp only [i₀] at d₀
  simp only [i₁] at d₁
  have S₀ : S 0=(![1,0,-q z 0]:Ix3→ℝ) := by
    funext j
    fin_cases j <;> norm_num [S,normTransverseActualHorizontal,q,normActualTransverseShiftRatio]
  have S₁ : S 1=(![0,1,-q z 1]:Ix3→ℝ) := by
    funext j
    fin_cases j <;> norm_num [S,normTransverseActualHorizontal,q,normActualTransverseShiftRatio]
  rw [S₀,S₁]
  norm_num [normOriginalSpatialPair,dotProduct,Matrix.mulVec,normStationaryActualShiftCurl,
    Fin.sum_univ_succ,d₀,d₁,B]
  ring

private theorem norm_actual_planar_shift_horizontal_chain_word
    (q:E→Fin 2→ℝ) (Z:ℝ) (v:X→ℝ) (a:U) (vr:ContDiffAt ℝ 2 v a.2)
    (qr:∀i,DifferentiableAt ℝ (fun y=>q y i) (normPhysicalUnscaledTransverseCollar Z v a))
    (i j:Fin 2) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let u := normTruePlanarEndpointAxis j
    fderiv ℝ (fun y=>normActualTransverseShiftOffPlane q Z v y i) a (0,u)=
      fderiv ℝ (fderiv ℝ v) a.2 u (normTruePlanarEndpointAxis i)+
      D (fun y=>q y i) (endUnitAxis j.castSucc) (P a)+
      fderiv ℝ v a.2 u*D (fun y=>q y i) (endUnitAxis 2) (P a) := by
  intro P u
  let vᵢ := normTruePlanarEndpointAxis i
  let S := ContinuousLinearMap.snd ℝ ℝ X
  have hd := (vr.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have h₁ := ((ContinuousLinearMap.apply ℝ ℝ vᵢ).hasFDerivAt.comp a.2 hd.hasFDerivAt).comp a S.hasFDerivAt
  have pR := (norm_actual_physical_collar_map_is_C2 Z v a vr).differentiableAt (by decide)
  have h₂ := (qr i).hasFDerivAt.comp a pR.hasFDerivAt
  have eq := congrArg (fun T:U→L[ℝ]ℝ=>T (0,u)) (h₁.add h₂).fderiv
  change fderiv ℝ (fun y=>normActualTransverseShiftOffPlane q Z v y i) a (0,u)=
    fderiv ℝ (fderiv ℝ v) a.2 u vᵢ+
    fderiv ℝ (fun y=>q y i) (P a) (fderiv ℝ P a (0,u)) at eq
  have H : fderiv ℝ P a (0,u)=endUnitAxis j.castSucc+fderiv ℝ v a.2 u • endUnitAxis 2 := by
    rw [norm_actual_physical_w_and_horizontal_axes Z v a (vr.differentiableAt (by decide)) u 0,add_zero]
    fin_cases j <;> simp [u,normTruePlanarEndpointAxis,normOriginalPlanarPhysicalPoint]
  rw [eq,H,map_add,map_smul]
  unfold normActualOrdinaryPartial
  simp only [smul_eq_mul]
  ring

theorem norm_actual_physical_tilt_curl_same_db
    (b:E→Ix3→ℝ) (Z:ℝ) (v:X→ℝ) (a:U) (vr:ContDiffAt ℝ 2 v a.2)
    (hb:∀i,DifferentiableAt ℝ (fun y=>b y i) (normPhysicalUnscaledTransverseCollar Z v a))
    (B₀:b (normPhysicalUnscaledTransverseCollar Z v a) (2:Ix3)≠0) :
    let z := normPhysicalUnscaledTransverseCollar Z v a
    let q := normActualTransverseShiftRatio b
    let S := normTransverseActualHorizontal (b z)
    let A := normActualTransverseShiftOffPlane q Z v
    let w := ((1,0):U)
    normOriginalSpatialPair (fun i j=>normStationaryActualShiftCurl b z i j) (S 0) (S 1)=
      b z 2*(fderiv ℝ (fun y=>A y 1) a (0,normTruePlanarEndpointAxis 0)-
        fderiv ℝ (fun y=>A y 0) a (0,normTruePlanarEndpointAxis 1)-
        A a 0*fderiv ℝ (fun y=>A y 1) a w+A a 1*fderiv ℝ (fun y=>A y 0) a w) := by
  intro z q S A w
  have qR (i:Fin 2) : DifferentiableAt ℝ (fun y=>q y i) z := by
    have dᵢ : DifferentiableAt ℝ (fun y:E=>b y i.castSucc) z := hb i.castSucc
    have b₂ : DifferentiableAt ℝ (fun y:E=>b y 2) z := hb 2
    change DifferentiableAt ℝ (fun y=>b y i.castSucc/b y 2) z
    simp only [div_eq_mul_inv]
    exact dᵢ.mul (b₂.inv B₀)
  have L := norm_actual_raw_horizontal_db_drops_B_derivatives b z hb B₀
  have p := norm_actual_planar_shift_horizontal_chain_word q Z v a vr qR 1 0
  have r := norm_actual_planar_shift_horizontal_chain_word q Z v a vr qR 0 1
  have v₀ := (norm_actual_transverse_A_and_Aw_same_q_axis q Z v a vr qR 0).2
  have v₁ := (norm_actual_transverse_A_and_Aw_same_q_axis q Z v a vr qR 1).2
  change fderiv ℝ (fun y=>A y 1) a (0,normTruePlanarEndpointAxis 0)=_ at p
  change fderiv ℝ (fun y=>A y 0) a (0,normTruePlanarEndpointAxis 1)=_ at r
  rw [L,p,r,v₀,v₁]
  rw [vr.isSymmSndFDerivAt (by simp) (normTruePlanarEndpointAxis 0) (normTruePlanarEndpointAxis 1)]
  unfold A normActualTransverseShiftOffPlane
  have Z₀ : normPhysicalUnscaledTransverseCollar Z v a=z := rfl
  have C₀ : (0:Fin 2).castSucc=(0:Ix3) := rfl
  have C₁ : (1:Fin 2).castSucc=(1:Ix3) := rfl
  simp only [Z₀,C₀,C₁]
  unfold q
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_raw_horizontal_db_drops_B_derivatives
#print axioms EMClassification.norm_actual_physical_tilt_curl_same_db
