import C30RSeatSpin.OriginalPhysicalTheTrueOpticalSlopeFactorDoesNotCostAThirdHeightDerivativeInTheActualInducedCurvatureR3
import TOD4_GRAPH_ACTUAL_OUTER_SAME_HEIGHT_DILATION_WORDS_R2
import integration_tod3.RestActualRemainderHessianLogStep

/-! In a genuine unscaled ADM chart the available weak first and second
height prices become actual derivative bounds on every native radial
window. The rescaled Gram here is the pullback of the very same raw
Gram by an affine coordinate map, not a different metric at infinity. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Metric Matrix Topology Tod4 SpinClifford
open RestHarmonic SpatialChartCovariance PairedGeometry SwitchedFlux
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false

private abbrev scaleD (i : Ix3) (f : SpaceModel→ℝ) (x : SpaceModel) :=
  normCutSpatialPartial f x i

private theorem scaleWord_nil (f : SpaceModel→ℝ) :
    actualGraphIteratedAxisDerivative [] f=f := rfl

private theorem scaleWord_cons (i : Ix3) (I : List Ix3) (f : SpaceModel→ℝ) :
    actualGraphIteratedAxisDerivative (i::I) f=scaleD i (actualGraphIteratedAxisDerivative I f) := rfl

private theorem scaleD_add (i : Ix3) (f g : SpaceModel→ℝ) (x : SpaceModel)
    (fD : DifferentiableAt ℝ f x) (gD : DifferentiableAt ℝ g x) :
    scaleD i (fun y=>f y+g y) x=scaleD i f x+scaleD i g x := by
  unfold scaleD normCutSpatialPartial
  change fderiv ℝ (f+g) x (endUnitAxis i)=_
  rw [(fD.hasFDerivAt.add gD.hasFDerivAt).fderiv,ContinuousLinearMap.add_apply]

set_option maxHeartbeats 12500000 in
theorem the_same_raw_optical_graph_and_weighted_native_two_jets_give_uniform_full_scalar_curvature_on_the_true_harmonic_ADM_tail
    (h a : SpatialCov2) (θ : SpaceModel→V3) (v c : SpaceModel→ℝ)
    (R K : ℝ) (R0 : 1≤R) (K0 : 0≤K)
    (hs : ∀i j,ContDiffOn ℝ ∞ (fun y=>h y i j) (restActualExteriorOpen R))
    (as : ∀i j,ContDiffOn ℝ ∞ (fun y=>a y i j) (restActualExteriorOpen R))
    (ts : ∀i,ContDiffOn ℝ ∞ (fun y=>θ y i) (restActualExteriorOpen R))
    (vs : ContDiffOn ℝ ∞ v (restActualExteriorOpen R))
    (cs : ContDiffOn ℝ ∞ c (restActualExteriorOpen R))
    (sym : ∀y∈restActualExteriorOpen R,∀i j,h y i j=h y j i)
    (pos : ∀y∈restActualExteriorOpen R,∀u:Tangent,u≠0→0<spinPhysicalQuadratic (h y) u)
    (exactH : ∀y∈restActualExteriorOpen R,∀i j,
      h y i j=a y i j-(c y*(scaleD i v y+θ y i))*(c y*(scaleD j v y+θ y j)))
    (inverse : ∀y∈restActualExteriorOpen R,∀i j,|((‖y‖^2 • h y)⁻¹) i j|≤K)
    (ap : ∀y∈restActualExteriorOpen R,∀i j (I:List Ix3),I.length≤2→
      ‖y‖^(2+I.length)*|actualGraphIteratedAxisDerivative I (fun z=>a z i j) y|≤K)
    (tp : ∀y∈restActualExteriorOpen R,∀i (I:List Ix3),I.length≤2→
      ‖y‖^(1+I.length)*|actualGraphIteratedAxisDerivative I (fun z=>θ z i) y|≤K)
    (vp : ∀y∈restActualExteriorOpen R,∀(I:List Ix3),1≤I.length→I.length≤2→
      ‖y‖^I.length*|actualGraphIteratedAxisDerivative I v y|≤K)
    (cp : ∀y∈restActualExteriorOpen R,∀(I:List Ix3),I.length≤2→
      ‖y‖^I.length*|actualGraphIteratedAxisDerivative I c y|≤K) :
    ∃ B≥0,∀x : SpaceModel,2*R<‖x‖→|actualNativeFullScalarCurvature h x|≤B := by
  let C := 64*K+4*K^2
  have C0 : 0≤C := by dsimp only [C];positivity
  have C1 : K≤C := by dsimp only [C];nlinarith only [K0,sq_nonneg K]
  have C2 : 2*K≤C := by dsimp only [C];nlinarith only [K0,sq_nonneg K]
  have C3 : 4*K^2≤C := by dsimp only [C];linarith only [K0]
  have C4 : 64*K≤C := by dsimp only [C];nlinarith only [sq_nonneg K]
  refine ⟨actualPhysicalOpticalCurvatureTwoJetPrice C,?_,?_⟩
  · unfold actualPhysicalOpticalCurvatureTwoJetPrice
    positivity
  intro x far
  let O := restActualExteriorOpen R
  let r := ‖x‖
  let ρ := r/4
  let P := actualGraphOuterDilation x ρ
  let U := ball (0:SpaceModel) 2
  have Uo : IsOpen U := isOpen_ball
  have Oo : IsOpen O := rest_actual_exterior_isOpen R
  have r0 : 0<r := by dsimp only [r] at *;linarith only [far,R0]
  have p0 : 0<ρ := div_pos r0 (by norm_num)
  have u0 : (0:SpaceModel)∈U := mem_ball_self (by norm_num)
  have Px : P 0=x := by simp [P,actualGraphOuterDilation]
  have compar (y : SpaceModel) (hy : y∈U) : r/2≤‖P y‖ ∧ ‖P y‖≤2*r :=
    rest_actual_outer_affine_annulus_comparability x y r0 hy
  have mapP : MapsTo P U O := by
    intro y hy
    change R<‖P y‖
    have a := (compar y hy).1
    linarith only [far,a]
  have PS : ContDiffOn ℝ ∞ P U := (contDiff_const.add (contDiff_id.const_smul ρ)).contDiffOn
  let aa : SpatialCov2 := fun y i j=>ρ^2*a (P y) i j
  let tt : SpaceModel→V3 := fun y i=>ρ*θ (P y) i
  let vv : SpaceModel→ℝ := fun y=>v (P y)
  let cc : SpaceModel→ℝ := fun y=>c (P y)
  let ξ := fun (j : Ix3) y=>scaleD j vv y+tt y j
  let b := fun (j : Ix3) y=>cc y*ξ j y
  let gg : SpatialCov2 := fun y i j=>aa y i j-b i y*b j y
  have aS (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>aa y i j) U :=
    contDiffOn_const.mul ((as i j).comp PS mapP)
  have tS (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>tt y i) U :=
    contDiffOn_const.mul ((ts i).comp PS mapP)
  have vS : ContDiffOn ℝ ∞ vv U := vs.comp PS mapP
  have cS : ContDiffOn ℝ ∞ cc U := cs.comp PS mapP
  have dS {f : SpaceModel→ℝ} (fc : ContDiffOn ℝ ∞ f U) (i : Ix3) :
      ContDiffOn ℝ ∞ (scaleD i f) U :=
    rest_actual_axis_ContDiffOn_all U Uo f fc i
  have drg (i : Ix3) (y : SpaceModel) (hy : y∈U) : scaleD i vv y=ρ*scaleD i v (P y) := by
    have E := actualGraph_outer_same_height_axis_words_scale x ρ 1 v O U Oo Uo mapP vs [i] hy
    simpa only [scaleWord_cons,scaleWord_nil,List.length_cons,List.length_nil,
      zero_add,pow_one,one_mul,vv,P] using E
  have gEq (y : SpaceModel) (hy : y∈U) : gg y=ρ^2 • h (P y) := by
    ext i j
    change ρ^2*a (P y) i j-(c (P y)*(scaleD i vv y+ρ*θ (P y) i))*
      (c (P y)*(scaleD j vv y+ρ*θ (P y) j))=ρ^2*h (P y) i j
    rw [drg i y hy,drg j y hy,exactH (P y) (mapP hy) i j]
    ring
  have Jac (y : SpaceModel) : actualChartJacobian P y=(ρ • (1:SpinRealMatrix)) := by
    let q := actualGraph_outer_affine_dilation_fderiv x ρ y
    rw [actual_spatial_written_Jacobian_matches_native P y q.differentiableAt]
    change actualSpatialTransferMatrix (fderiv ℝ P y)=_
    rw [q.fderiv]
    ext i j
    simp [actual_spatial_transfer_axis,Matrix.one_apply,show ∀i j : Ix3,endUnitAxis j i=(if j=i then 1 else 0) from fun i j=>rfl,eq_comm]
  have Jpos (y : SpaceModel) (hy : y∈U) : IsUnit (actualChartJacobian P y).det := by
    rw [Jac,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 3 p0.ne')
  have pullG (y : SpaceModel) (hy : y∈U) : gg y=actualCoordinatePull P h y := by
    rw [gEq y hy,actualCoordinatePull,Jac,Matrix.transpose_smul,Matrix.transpose_one,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul,pow_two]
  have sg (y : SpaceModel) (hy : y∈U) : ∀i j,gg y i j=gg y j i := by
    intro i j
    rw [gEq y hy,Matrix.smul_apply,Matrix.smul_apply,sym (P y) (mapP hy) i j]
  have pg (y : SpaceModel) (hy : y∈U) : ∀u:Tangent,u≠0→0<spinPhysicalQuadratic (gg y) u := by
    rw [pullG y hy]
    exact actual_spatial_metric_pull_positive (h (P y)) (actualChartJacobian P y) (Jpos y hy) (pos (P y) (mapP hy))
  have invG (y : SpaceModel) (hy : y∈U) (i j : Ix3) : |(gg y)⁻¹ i j|≤C := by
    let s := ‖P y‖
    let q := (ρ/s)^2
    let H := s^2 • h (P y)
    have s0 : 0<s := (half_pos r0).trans_le (compar y hy).1
    have q0 : 0<q := by dsimp only [q];positivity
    have Hunit : IsUnit H.det := by
      change IsUnit (s^2 • h (P y)).det
      rw [Matrix.det_smul]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ s0.ne'))).mul
        (actual_native_spin_h_det_unit _ (sym (P y) (mapP hy)) (pos (P y) (mapP hy)))
    have hQ : gg y=q • H := by
      rw [gEq y hy]
      change ρ^2 • h (P y)=(ρ/s)^2 • (s^2 • h (P y))
      have num : (ρ/s)^2*s^2=ρ^2 := by
        rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ s0.ne')]
      rw [smul_smul,num]
    have gI : (gg y)⁻¹=q⁻¹ • H⁻¹ := by
      rw [hQ]
      exact Matrix.inv_smul' (A:=H) (Units.mk0 q q0.ne') Hunit
    have rS : s/ρ≤8 := by
      apply (div_le_iff₀ p0).mpr
      have e := (compar y hy).2
      dsimp only [s,ρ] at *
      linarith only [e]
    have qI : q⁻¹≤64 := by
      dsimp only [q]
      rw [←inv_pow,inv_div]
      exact (pow_le_pow_left₀ (div_nonneg s0.le p0.le) rS 2).trans_eq (by norm_num)
    rw [gI,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr q0)]
    exact (mul_le_mul qI (inverse (P y) (mapP hy) i j) (abs_nonneg _) (by norm_num)).trans C4
  have scaled (f : SpaceModel→ℝ) (fc : ContDiffOn ℝ ∞ f O) (m : ℕ) (I : List Ix3)
      (y : SpaceModel) (hy : y∈U)
      (bnd : ‖P y‖^(m+I.length)*|actualGraphIteratedAxisDerivative I f (P y)|≤K) :
      |actualGraphIteratedAxisDerivative I (fun z=>ρ^m*f (P z)) y|≤K := by
    rw [actualGraph_outer_same_height_axis_words_scale x ρ (ρ^m) f O U Oo Uo mapP fc I hy,
      abs_mul,abs_of_nonneg (mul_nonneg (pow_nonneg p0.le _) (pow_nonneg p0.le _)),←pow_add]
    have a : ρ≤‖P y‖ := by
      have b := (compar y hy).1
      dsimp only [ρ]
      linarith only [b,r0]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p0.le a _) (abs_nonneg _)).trans bnd
  have aaB (y : SpaceModel) (hy : y∈U) (i j k : Ix3) :
      |scaleD k (fun z=>aa z i j) y|≤K ∧
        ∀l,|scaleD l (scaleD k (fun z=>aa z i j)) y|≤K := by
    exact ⟨scaled _ (as i j) 2 [k] y hy (ap (P y) (mapP hy) i j [k] (by simp)),
      fun l=>scaled _ (as i j) 2 [l,k] y hy (ap (P y) (mapP hy) i j [l,k] (by simp))⟩
  have thetaB (y : SpaceModel) (hy : y∈U) (i : Ix3) :
      |tt y i|≤K ∧ ∀ j,|scaleD j (fun z=>tt z i) y|≤K ∧
        ∀l,|scaleD l (scaleD j (fun z=>tt z i)) y|≤K := by
    refine ⟨?_,fun j=>⟨?_,fun l=>?_⟩⟩
    · simpa only [pow_one,scaleWord_nil,tt] using scaled _ (ts i) 1 [] y hy (tp (P y) (mapP hy) i [] (by simp))
    · simpa only [pow_one,scaleWord_cons,scaleWord_nil,tt] using scaled _ (ts i) 1 [j] y hy (tp (P y) (mapP hy) i [j] (by simp))
    · simpa only [pow_one,scaleWord_cons,scaleWord_nil,tt] using scaled _ (ts i) 1 [l,j] y hy (tp (P y) (mapP hy) i [l,j] (by simp))
  have heightB (y : SpaceModel) (hy : y∈U) (i : Ix3) :
      |scaleD i vv y|≤K ∧ ∀j,|scaleD j (scaleD i vv) y|≤K := by
    refine ⟨?_,fun j=>?_⟩
    · have B := scaled v vs 0 [i] y hy (by simpa only [zero_add] using vp (P y) (mapP hy) [i] (by simp) (by simp))
      simpa only [pow_zero,one_mul,scaleWord_cons,scaleWord_nil,vv] using B
    · have B := scaled v vs 0 [j,i] y hy (by simpa only [zero_add] using vp (P y) (mapP hy) [j,i] (by simp) (by simp))
      simpa only [pow_zero,one_mul,scaleWord_cons,scaleWord_nil,vv] using B
  have factorB (y : SpaceModel) (hy : y∈U) :
      |cc y|≤K ∧ ∀i,|scaleD i cc y|≤K ∧ ∀j,|scaleD j (scaleD i cc) y|≤K := by
    refine ⟨?_,fun i=>⟨?_,fun j=>?_⟩⟩
    · simpa only [pow_zero,one_mul,scaleWord_cons,scaleWord_nil,cc] using scaled c cs 0 [] y hy (by simpa only [zero_add] using cp (P y) (mapP hy) [] (by simp))
    · simpa only [pow_zero,one_mul,scaleWord_cons,scaleWord_nil,cc] using scaled c cs 0 [i] y hy (by simpa only [zero_add] using cp (P y) (mapP hy) [i] (by simp))
    · simpa only [pow_zero,one_mul,scaleWord_cons,scaleWord_nil,cc] using scaled c cs 0 [j,i] y hy (by simpa only [zero_add] using cp (P y) (mapP hy) [j,i] (by simp))
  have ξS (i : Ix3) : ContDiffOn ℝ ∞ (ξ i) U := (dS vS i).add (tS i)
  have ξB (y : SpaceModel) (hy : y∈U) (i : Ix3) :
      |ξ i y|≤2*K ∧ ∀j,|scaleD j (ξ i) y|≤2*K := by
    have z := (abs_add_le (scaleD i vv y) (tt y i)).trans
      (add_le_add (heightB y hy i).1 (thetaB y hy i).1)
    refine ⟨z.trans_eq (by ring),fun j=>?_⟩
    change |scaleD j (fun z=>scaleD i vv z+tt z i) y|≤_
    rw [scaleD_add j _ _ y
      (((dS vS i).contDiffAt (Uo.mem_nhds hy)).differentiableAt (by simp))
      (((tS i).contDiffAt (Uo.mem_nhds hy)).differentiableAt (by simp))]
    exact ((abs_add_le _ _).trans (add_le_add ((heightB y hy i).2 j) ((thetaB y hy i).2 j).1)).trans_eq (by ring)
  have bB (y : SpaceModel) (hy : y∈U) (i : Ix3) :
      |b i y|≤C ∧ ∀j,|scaleD j (b i) y|≤C := by
    have n : |cc y*ξ i y|≤K*(2*K) := by
      rw [abs_mul]
      exact mul_le_mul (factorB y hy).1 (ξB y hy i).1 (abs_nonneg _) K0
    refine ⟨n.trans (le_trans (by nlinarith only [sq_nonneg K]) C3),fun j=>?_⟩
    have deriv : scaleD j (fun z=>cc z*ξ i z) y=scaleD j cc y*ξ i y+cc y*scaleD j (ξ i) y :=
      rest_actual_coordinate_direction_product cc (ξ i) y (endUnitAxis j)
        ((cS.contDiffAt (Uo.mem_nhds hy)).differentiableAt (by simp))
        (((ξS i).contDiffAt (Uo.mem_nhds hy)).differentiableAt (by simp))
    change |scaleD j (fun z=>cc z*ξ i z) y|≤_
    rw [deriv]
    have n₁ : |scaleD j cc y*ξ i y|≤K*(2*K) := by
      rw [abs_mul]; exact mul_le_mul ((factorB y hy).2 j).1 (ξB y hy i).1 (abs_nonneg _) K0
    have n₂ : |cc y*scaleD j (ξ i) y|≤K*(2*K) := by
      rw [abs_mul]; exact mul_le_mul (factorB y hy).1 ((ξB y hy i).2 j) (abs_nonneg _) K0
    exact (((abs_add_le _ _).trans (add_le_add n₁ n₂)).trans_eq (by ring)).trans C3
  have B := the_same_actual_induced_optical_graph_with_its_original_nonconstant_slope_factor_pays_full_scalar_curvature_from_the_two_height_jets
    aa tt vv cc U Uo aS tS vS cS sg pg C C0 invG
    (fun y hy i j k=>⟨(aaB y hy i j k).1.trans C1,fun l=>((aaB y hy i j k).2 l).trans C1⟩)
    bB (fun y hy=>⟨(factorB y hy).1.trans C1,fun j=>⟨((factorB y hy).2 j).1.trans C1,
      fun l=>(((factorB y hy).2 j).2 l).trans C1⟩⟩)
    (fun y hy i=>⟨(ξB y hy i).1.trans C2,fun j=>⟨((ξB y hy i).2 j).trans C2,
      fun l=>(((thetaB y hy i).2 j).2 l).trans C1⟩⟩) 0 u0
  have eqG : gg=ᶠ[𝓝 (0:SpaceModel)] actualCoordinatePull P h :=
    (Uo.eventually_mem u0).mono (fun y hy=>pullG y hy)
  have S := (actual_spatial_ricci_and_scalar_pull h P U O Uo Oo PS mapP Jpos hs
    (fun y hy=>Matrix.ext (fun i j=>sym y hy j i)) pos 0 u0).2
  rw [←actual_native_scalar_curvature_on_same_germ eqG,Px] at S
  rw [←S]
  exact B

#print axioms the_same_raw_optical_graph_and_weighted_native_two_jets_give_uniform_full_scalar_curvature_on_the_true_harmonic_ADM_tail
end
end EMClassification.Tod3.C30RSeatFlux
