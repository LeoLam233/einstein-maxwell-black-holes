import TOD2_NORM_TRUE_COLLAR_D_O_PHYSICAL_GERMS
import TOD2_NORM_TRUE_MIXED_REMAINDER_IS_PLANAR_ROW_R2
import TOD2_NORM_COLLAR_NATIVE_VERTICAL_WORDS_R2

/-! Apply the mixed remainder estimate to the real same
stationary metric and Faraday in the true unscaled collar.
The remaining numerical rows are strictly native prices:
the f_ww jet, w derivative of physical D, and A/C/ell. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Topology ContDiff Matrix BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4930
set_option maxHeartbeats 4880000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder
local notation "V" => SpaceTimeModel
local notation "w" => normTransverseVerticalDirection
local notation "u" => normTransverseHorizDirection
local notation "d" => normTransverseActualDirectional

theorem norm_actual_true_native_physical_mixed_price
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (F:Cov2)
    (Z:ℝ) (z0:0<Z) (v:X→ℝ) (vr:ContDiff ℝ 2 v) (x:X) (τ:ℝ) (τ0:0≤τ) (τ1:τ≤1/48)
    (raw:∀ᶠ a in 𝓝 ((0,x):U),
      let y := normPhysicalUnscaledTransverseCollar Z v a
      DifferentiableAt ℝ f y ∧ (∀i,DifferentiableAt ℝ (fun z=>b z i) y) ∧
      0<f y ∧ (∀i j,h y i j=h y j i) ∧ 1/2≤b y 2 ∧
      (∀i j:Ix3,|h y i j-(if i=j then 1 else 0)|≤τ) ∧
      ∀i:Fin 2,|normActualTransverseShiftRatio b y i|≤τ)
    (R K κ ε Xₘ:ℝ) (r:0<R) (k:1≤K) (rκ:0≤κ)
    (φ:X→ℂ)
    (native:
      let P := normPhysicalUnscaledTransverseCollar Z v
      let x₀ := P (0,x)
      let q := normActualTransverseShiftRatio b
      let A := normActualTransverseShiftOffPlane q Z v
      let c := fun y=>normActualRawPhaseC (normActualStationaryRawPhaseField f b h y)
      let ell := normActualNativeEllOfRawWords f b h
      let ωraw := normActualNativeTwistCutWords f b h
      ContDiffAt ℝ 2 f x₀ ∧
      (∀i:Fin 2,DifferentiableAt ℝ (fun y=>q y i) x₀ ∧ |A (0,x) i|≤K ∧
        R*|normActualOrdinaryPartial (fun y=>q y i) (endUnitAxis 2) x₀|≤K*κ) ∧
      (∀i j:Fin 2,DifferentiableAt ℝ (fun y=>c y i j) x₀ ∧ |c x₀ i j|≤K ∧
        R*|normActualOrdinaryPartial (fun y=>c y i j) (endUnitAxis 2) x₀|≤K*κ) ∧
      (∀i:Fin 2,DifferentiableAt ℝ (fun y=>ell y i) x₀ ∧ R*|ell x₀ i|≤K*κ ∧
        R^2*|normActualOrdinaryPartial (fun y=>ell y i) (endUnitAxis 2) x₀|≤K*κ) ∧
      DifferentiableAt ℝ (fun y=>ωraw y (2:Ix3).succ) x₀ ∧
      R^2*|normActualOrdinaryPartial (fun y=>ωraw y (2:Ix3).succ) (endUnitAxis 2) x₀|≤K*κ ∧
      R^2*|normActualOrdinaryPartial (normActualOrdinaryPartial f (endUnitAxis 2)) (endUnitAxis 2) x₀|≤K*κ)
    (maxwell:
      let y := normActualNormalizedCollarNativeMark Z v (0,x)
      let P := normNativeOriginalSpatialProjection
      let g : Cov2 := fun z=>normOriginalStationaryMetricBlock (f (P z)) (b (P z)) (h (P z))
      let B := writtenFixedHodge g F 1
      let W := normNativeSourceTwist g 1
      let A := chartB F y (eAxis 0)
      let E₁ := chartB B y (eAxis 0)
      let J := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ SpaceModel) Z v (0,x)
      DifferentiableAt ℝ W y ∧
      (∀u' v',sectionExteriorAt W y u' v'=4*(A u'*E₁ v'-A v'*E₁ u')) ∧
      (∀a:X,fderiv ℝ φ x a=(chartB F (J x) (eAxis 0) (fderiv ℝ J x a):ℂ)+
        Complex.I*(chartB B (J x) (eAxis 0) (fderiv ℝ J x a):ℂ)) ∧
      ∃L:ℝ,R*(8*L*Xₘ)≤K*ε*Xₘ ∧ |A (eAxis 3)|≤L ∧ |E₁ (eAxis 3)|≤L)
    (φₚ:∀i:Fin 2,‖fderiv ℝ φ x (normTruePlanarEndpointAxis i)‖≤Xₘ) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let J := normActualNormalizedCollarNativeMark Z v
    let g : Cov2 := fun z=>let y := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f y) (b y) (h y)
    let L := f∘P
    let A := normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v
    let C := fun y=>normActualRawPhaseC (normActualStationaryRawPhaseField f b h (P y))
    let D := fun a=>sectionPullOne J (normNativeSourceTwist g 1) (0,a) w
    let G := fun a=>d (0,a) w L
    let rem := normGrad D x-normTransverseAct (C (0,x)) (normGrad G x)
    let U₀ := fun j=>d (0,x) (u j) L
    let cost := |D x|+(|A (0,x) 0|/R+|A (0,x) 1|/R)+(|U₀ 0|+|U₀ 1|)+|G x|+|L (0,x)|/R
    R*|rem.1|≤12*(K*K*κ)*cost+K*ε*Xₘ ∧ R*|rem.2|≤12*(K*K*κ)*cost+K*ε*Xₘ := by
  intro P J g L A C D G rem U₁ cost
  let a : U := (0,x)
  let z := J a
  let B := writtenFixedHodge g F 1
  let W := normNativeSourceTwist g 1
  let ell := fun y=>normActualNativeEllOfRawWords f b h (P y)
  let Dc := fun y=>sectionPullOne J W y w
  let Gc := fun y=>d y w L
  obtain ⟨fr,qr,cc,ellr,dr,dw,gw⟩ := native
  obtain ⟨wr,src,φRead,Lₘ,main,mv,nv⟩ := maxwell
  have JR := norm_actual_native_collar_mark_C2_and_vertical Z v a vr.contDiffAt
  have pR := norm_actual_physical_collar_map_is_C2 Z v a vr.contDiffAt
  have f2 : ContDiffAt ℝ 2 L a := fr.comp a pR
  have gr := norm_actual_native_D_vertical_and_G_full_same_pull J W L a JR.1 wr f2
  have fR : ∀ᶠ y in 𝓝 a,DifferentiableAt ℝ f (P y) := raw.mono (fun y hy=>hy.1)
  have Dread := (norm_actual_true_collar_D_Omega_same_raw_germs f b h Z v vr a
    (raw.mono fun y hy=>⟨hy.1,hy.2.1⟩)).1
  have Da : R^2*|d a w Dc|≤K*κ := by
    unfold normTransverseActualDirectional
    rw [Dread.fderiv_eq]
    change R^2*|fderiv ℝ ((fun y=>normActualNativeTwistCutWords f b h y (2:Ix3).succ)∘P) a w|≤K*κ
    rw [norm_actual_physical_vert_reads_native_at _ Z v a vr.contDiffAt dr]
    exact dw
  have Ga : R^2*|d a w Gc|≤K*κ := by
    have q := (norm_actual_physical_vertical_word_twice f Z v a vr fr fR).2
    change d a w Gc=_ at q
    rw [q]
    exact gw
  have hA (i:Fin 2) := norm_actual_transverse_A_and_Aw_same_q_axis
    (normActualTransverseShiftRatio b) Z v a vr.contDiffAt (fun i=>(qr i).1) i
  have hC (i j:Fin 2) : DifferentiableAt ℝ (fun y=>C y i j) a :=
    (cc i j).1.comp a (pR.differentiableAt (by decide))
  have hL (i:Fin 2) : DifferentiableAt ℝ (fun y=>ell y i) a :=
    (ellr i).1.comp a (pR.differentiableAt (by decide))
  have cW (i j:Fin 2) : R*|d a w (fun y=>C y i j)|≤K*κ := by
    change R*|fderiv ℝ ((fun y=>normActualRawPhaseC (normActualStationaryRawPhaseField f b h y) i j)∘P) a w|≤_
    rw [norm_actual_physical_vert_reads_native_at _ Z v a vr.contDiffAt (cc i j).1]
    exact (cc i j).2.2
  have lW (i:Fin 2) : R^2*|d a w (fun y=>ell y i)|≤K*κ := by
    change R^2*|fderiv ℝ ((fun y=>normActualNativeEllOfRawWords f b h y i)∘P) a w|≤_
    rw [norm_actual_physical_vert_reads_native_at _ Z v a vr.contDiffAt (ellr i).1]
    exact (ellr i).2.2
  have W₁ (i:Fin 2) : R*|d a w (fun y=>A y i)|≤K*κ := by
    change R*|fderiv ℝ (fun y=>A y i) a (1,0)|≤_
    rw [(hA i).2]
    exact (qr i).2.2
  have φeq (i:Fin 2) :
      fderiv ℝ φ x (normTruePlanarEndpointAxis i)=
        (chartB F z (eAxis 0) (fderiv ℝ J a (u i)):ℂ)+
          Complex.I*(chartB B z (eAxis 0) (fderiv ℝ J a (u i)):ℂ) := by
    have ee : u i=(0,normTruePlanarEndpointAxis i) := by fin_cases i <;> rfl
    rw [ee]
    change fderiv ℝ φ x (normTruePlanarEndpointAxis i)=
      (sectionPullOne J (fun y=>chartB F y (eAxis 0)) a (0,normTruePlanarEndpointAxis i):ℂ) +
      Complex.I*(sectionPullOne J (fun y=>chartB B y (eAxis 0)) a (0,normTruePlanarEndpointAxis i):ℂ)
    rw [←norm_actual_native_collar_horizontal_reads_same_plane Z z0 v x vr.contDiffAt
      (fun y=>chartB F y (eAxis 0)) (normTruePlanarEndpointAxis i),
      ←norm_actual_native_collar_horizontal_reads_same_plane Z z0 v x vr.contDiffAt
      (fun y=>chartB B y (eAxis 0)) (normTruePlanarEndpointAxis i)]
    exact φRead _
  have mixed := norm_physical_mixed_twist_from_same_collar_at J W
    (fun y=>chartB F y (eAxis 0)) (fun y=>chartB B y (eAxis 0)) a JR.1 wr src L A ell C
    f2 (fun i=>(hA i).1) hL hC
    (norm_actual_tilted_twist_Omega_from_raw_germ f b h Z v vr a τ τ0 τ1 raw)
    R K κ ε Lₘ Xₘ r k rκ main (by rw [JR.2];exact mv) (by rw [JR.2];exact nv)
    (fun i=>fderiv ℝ φ x (normTruePlanarEndpointAxis i)) φeq φₚ
    (fun i=>(qr i).2.1) W₁ (fun i j=>(cc i j).2.1) cW Da Ga (fun i=>(ellr i).2.1) lW
  have identity := norm_actual_collar_D_G_mixed_is_intrinsic_planar Dc Gc C x gr.1 gr.2
  rw [identity.1,identity.2]
  exact ⟨mixed 0,mixed 1⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_true_native_physical_mixed_price
