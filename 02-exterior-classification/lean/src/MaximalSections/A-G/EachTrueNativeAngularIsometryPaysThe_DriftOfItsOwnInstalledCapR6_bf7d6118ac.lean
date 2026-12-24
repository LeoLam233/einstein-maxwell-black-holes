import C30RTod5TheTrueSmoothAngularIsometryDifferentiatesToItsActualKillingRowsR4
import C30RTod5TheSameDegenerateRoundedStationaryModelHasExactlyTheOriginalRadialCurrentDerivativeAsItsCurvatureR7

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "Ang" => ℝ×ℝ
local notation "Form" => Ang→L[ℝ]Ang→L[ℝ]ℝ

def c30rTod5WrittenSymmetricPlaneGram (γ:Ang→Form)(y:Ang):Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ y (1,0) (1,0),γ y (1,0) (0,1);γ y (1,0) (0,1),γ y (0,1) (0,1)]

set_option maxHeartbeats 0 in
/-- The original Killing rows of a smooth true angular motion
preserve its actual determinant area, so there is no external
angular divergence equation for the cap barrier. -/
theorem c30rTod5_the_angular_killing_rows_of_the_same_original_cap_pay_its_densitized_plane_divergence
    (γ:Ang→Form)(Y:Ang→Ang)(z:Ang)(gD:DifferentiableAt ℝ γ z)(yD:DifferentiableAt ℝ Y z)
    (gs:∀v w,γ z v w=γ z w v)
    (gp:0<(c30rTod5WrittenSymmetricPlaneGram γ z).det)
    (kill:∀v w,(fderiv ℝ γ z (Y z)) v w+γ z (fderiv ℝ Y z v) w+γ z v (fderiv ℝ Y z w)=0):
    c30rTod5ActualPlaneVectorDivergence
      (fun y=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ y).det • Y y) z=0:=by
  let E:Ang:=(1,0)
  let F:Ang:=(0,1)
  let a (y:Ang):ℝ:=γ y E E
  let b (y:Ang):ℝ:=γ y E F
  let c (y:Ang):ℝ:=γ y F F
  let D (y:Ang):ℝ:=a y*c y-b y*b y
  let r (y:Ang):ℝ:=Real.sqrt (D y)
  let DY:=fderiv ℝ Y z
  have gd:∀y,(c30rTod5WrittenSymmetricPlaneGram γ y).det=D y:=by
    intro y
    simp [c30rTod5WrittenSymmetricPlaneGram,Matrix.det_fin_two,D,a,b,c,E,F]
  have dpos:0<D z:=gd z ▸ gp
  have coeff(v w:Ang):
      HasFDerivAt (fun y=>γ y v w)
        (((ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (Ang→L[ℝ]ℝ) v)).comp
          (fderiv ℝ γ z)) z:=by
    have hv:=gD.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    have hw:=hv.clm_apply (hasFDerivAt_const w z)
    convert hw using 1
    apply ContinuousLinearMap.ext
    intro u
    simp
  have A:HasFDerivAt a (fderiv ℝ a z) z:=(coeff E E).differentiableAt.hasFDerivAt
  have B:HasFDerivAt b (fderiv ℝ b z) z:=(coeff E F).differentiableAt.hasFDerivAt
  have C:HasFDerivAt c (fderiv ℝ c z) z:=(coeff F F).differentiableAt.hasFDerivAt
  have dst:HasFDerivAt D (a z • fderiv ℝ c z+c z • fderiv ℝ a z-
      (b z • fderiv ℝ b z+b z • fderiv ℝ b z)) z:= (A.mul C).sub (B.mul B)
  have dr:DifferentiableAt ℝ r z:=dst.differentiableAt.sqrt dpos.ne'
  have split(v:Ang):v=v.1 • E+v.2 • F:=by ext <;> simp [E,F,Prod.smul_mk]
  have gi(v:Ang):γ z v E=a z*v.1+b z*v.2:=by
    conv_lhs => rw [split v]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [gs F E]
    change v.1*a z+v.2*b z=_
    ring
  have gj(v:Ang):γ z v F=b z*v.1+c z*v.2:=by
    conv_lhs => rw [split v]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change v.1*b z+v.2*c z=_
    ring
  have da:fderiv ℝ a z (Y z)= (fderiv ℝ γ z (Y z)) E E:=by
    rw [(coeff E E).fderiv]
    rfl
  have db:fderiv ℝ b z (Y z)= (fderiv ℝ γ z (Y z)) E F:=by
    rw [(coeff E F).fderiv]
    rfl
  have dc:fderiv ℝ c z (Y z)= (fderiv ℝ γ z (Y z)) F F:=by
    rw [(coeff F F).fderiv]
    rfl
  have kA:=kill E E
  have kB:=kill E F
  have kC:=kill F F
  rw [←da,gs E (DY E),gi] at kA
  rw [←db,gs E (DY F),gj,gi] at kB
  rw [←dc,gs F (DY F),gj] at kC
  have Dd:fderiv ℝ D z (Y z)= -2*D z*((DY E).1+(DY F).2):=by
    rw [dst.fderiv]
    change a z*fderiv ℝ c z (Y z)+c z*fderiv ℝ a z (Y z)-
      (b z*fderiv ℝ b z (Y z)+b z*fderiv ℝ b z (Y z))=_
    dsimp only [D]
    linear_combination c z*kA-2*b z*kB+a z*kC
  have rd:fderiv ℝ r z (Y z)= -(r z)*((DY E).1+(DY F).2):=by
    have ss:= (Real.hasDerivAt_sqrt dpos.ne').hasFDerivAt.comp z dst
    change fderiv ℝ (Real.sqrt∘D) z (Y z)=_
    rw [ss.fderiv,ContinuousLinearMap.comp_apply]
    rw [← dst.fderiv, Dd]
    simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
    change (-2*D z*((DY E).1+(DY F).2))*(1/(2*r z))=_
    have sq:r z^2=D z:=Real.sq_sqrt dpos.le
    have rp:0<r z:=Real.sqrt_pos.2 dpos
    field_simp [rp.ne']
    rw [←sq]
    ring
  have d:=dr.hasFDerivAt.smul yD.hasFDerivAt
  have product:
      (fun y=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ y).det • Y y)=(fun y=>r y • Y y):=by
    funext y
    rw [gd]
  rw [product]
  unfold c30rTod5ActualPlaneVectorDivergence
  change (fderiv ℝ (r • Y) z E).1+(fderiv ℝ (r • Y) z F).2=0
  rw [d.fderiv]
  change (r z*(DY E).1+fderiv ℝ r z E* (Y z).1)+
    (r z*(DY F).2+fderiv ℝ r z F* (Y z).2)=0
  have sum:fderiv ℝ r z (Y z)=(Y z).1*fderiv ℝ r z E+(Y z).2*fderiv ℝ r z F:=by
    conv_lhs => rw [split (Y z)]
    simp only [map_add,map_smul,smul_eq_mul]
  rw [sum] at rd
  linear_combination rd


set_option maxHeartbeats 0 in
theorem c30rTod5_the_original_joint_angular_motion_gives_its_own_lapse_constancy_and_true_densitized_divergence
    (φ:ℝ×Ang→Ang)(γ:Ang→Form)(Γ:Ang→ℝ)(z:Ang)
    (φC:ContDiffAt ℝ 2 φ (0,z))(gC:DifferentiableAt ℝ γ z)(ΓD:DifferentiableAt ℝ Γ z)
    (id₀:(fun y:Ang=>φ (0,y))=ᶠ[𝓝 z] id)
    (gs:∀v w,γ z v w=γ z w v)(gp:0<(c30rTod5WrittenSymmetricPlaneGram γ z).det)
    (metric:∀v w,∀ᶠ t:ℝ in 𝓝 0,
      γ (φ (t,z)) (fderiv ℝ φ (t,z) (0,v)) (fderiv ℝ φ (t,z) (0,w))=γ z v w)
    (lapse:∀ᶠ t:ℝ in 𝓝 0,Γ (φ (t,z))=Γ z):
    let Y:=c30rTod5NativeWrittenAngularVelocity φ
    DifferentiableAt ℝ Y z ∧ fderiv ℝ Γ z (Y z)=0 ∧
    c30rTod5ActualPlaneVectorDivergence
      (fun y=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ y).det • Y y) z=0:=by
  intro Y
  let K:Ang→L[ℝ](ℝ×Ang):=(0:Ang→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Ang)
  let J:=fderiv ℝ φ (0,z)
  let ev:((ℝ×Ang)→L[ℝ]Ang)→L[ℝ]Ang:=ContinuousLinearMap.apply ℝ Ang ((1:ℝ),(0:Ang))
  have sp':ContDiffAt ℝ 1 (fderiv ℝ φ) (0,z):=φC.fderiv_right (by norm_num [minSmoothness])
  have sp:DifferentiableAt ℝ (fderiv ℝ φ) (0,z):=sp'.differentiableAt (by norm_num)
  have ss:DifferentiableAt ℝ (fderiv ℝ φ∘K) z:=sp.comp z K.differentiableAt
  have yd:DifferentiableAt ℝ Y z:=by
    change DifferentiableAt ℝ (ev∘(fderiv ℝ φ∘K)) z
    exact ev.differentiableAt.comp z ss
  have kill(v w:Ang):=(c30rTod5_the_same_jointly_smooth_angular_isometry_pays_its_actual_killing_row_on_every_pair_of_chart_vectors
    φ γ z v w φC gC id₀ (metric v w))
  have dt:HasDerivAt (fun t:ℝ=>(t,z)) (1,0) 0:=by
    have eq:(fun t:ℝ=>(t,z))=(fun t:ℝ=>((0:ℝ),z)+t • ((1:ℝ),(0:Ang))):=by
      funext t
      apply Prod.ext <;> simp [Prod.smul_mk]
    rw [eq]
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const ((1:ℝ),(0:Ang))).const_add ((0:ℝ),z))
  have dF:HasDerivAt (fun t:ℝ=>φ (t,z)) (Y z) 0:=
    (φC.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dt rfl
  have p₀:φ (0,z)=z:=id₀.self_of_nhds
  have der:HasDerivAt (fun t:ℝ=>Γ (φ (t,z))) (fderiv ℝ Γ z (Y z)) 0:=
    ΓD.hasFDerivAt.comp_hasDerivAt_of_eq 0 dF p₀.symm
  exact ⟨yd,der.unique ((hasDerivAt_const 0 (Γ z)).congr_of_eventuallyEq lapse),
    c30rTod5_the_angular_killing_rows_of_the_same_original_cap_pay_its_densitized_plane_divergence γ Y z gC yd gs gp kill⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_angular_killing_rows_of_the_same_original_cap_pay_its_densitized_plane_divergence
#print axioms EMClassification.Tod4.c30rTod5_the_original_joint_angular_motion_gives_its_own_lapse_constancy_and_true_densitized_divergence
