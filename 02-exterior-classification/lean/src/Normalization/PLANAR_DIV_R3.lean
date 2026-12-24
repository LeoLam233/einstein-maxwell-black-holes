import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual planar divergence of the twist multiplier in C30R L547–565.
The gradients of the normal lapse derivative cancel with the exact
matrix relation, so this is a first-order source cost. -/
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 3100

abbrev NormPlane := ℝ×ℝ

def normDot (u v : NormPlane) : ℝ := u.1*v.1+u.2*v.2

def normGrad (f : NormPlane→ℝ) (x : NormPlane) : NormPlane :=
  (fderiv ℝ f x (1,0), fderiv ℝ f x (0,1))

def normDiv (V : NormPlane→NormPlane) (x : NormPlane) : ℝ :=
  (fderiv ℝ V x (1,0)).1+(fderiv ℝ V x (0,1)).2

theorem norm_grad_mul {f g : NormPlane→ℝ} {x : NormPlane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normGrad (fun y=>f y*g y) x=f x • normGrad g x+g x • normGrad f x := by
  unfold normGrad
  have D : HasFDerivAt (fun y=>f y*g y) (f x • fderiv ℝ g x+g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [D.fderiv]
  ext <;> simp [smul_eq_mul]

theorem norm_grad_sub {f g : NormPlane→ℝ} {x : NormPlane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normGrad (fun y=>f y-g y) x=normGrad f x-normGrad g x := by
  unfold normGrad
  have H : HasFDerivAt (fun y=>f y-g y) (fderiv ℝ f x-fderiv ℝ g x) x := hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [H.fderiv]
  rfl

theorem norm_div_sub {U V : NormPlane→NormPlane} {x : NormPlane}
    (hu : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ V x) :
    normDiv (fun y=>U y-V y) x=normDiv U x-normDiv V x := by
  unfold normDiv
  have H : HasFDerivAt (fun y=>U y-V y) (fderiv ℝ U x-fderiv ℝ V x) x := hu.hasFDerivAt.sub hv.hasFDerivAt
  rw [H.fderiv]
  simp only [sub_apply,Prod.fst_sub,Prod.snd_sub]
  ring

theorem norm_div_smul {f : NormPlane→ℝ} {U : NormPlane→NormPlane} {x : NormPlane}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ U x) :
    normDiv (fun y=>f y • U y) x=normDot (normGrad f x) (U x)+f x*normDiv U x := by
  let L := fderiv ℝ f x
  let A := fderiv ℝ U x
  have d : HasFDerivAt (fun y=>f y • U y) _ x := hf.hasFDerivAt.smul hu.hasFDerivAt
  unfold normDiv normDot normGrad
  rw [d.fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem norm_div_id (x : NormPlane) : normDiv id x=2 := by
  unfold normDiv
  rw [(hasFDerivAt_id x).fderiv]
  norm_num [ContinuousLinearMap.id_apply]

def normPlaneAct (a b c d : ℝ) (v : NormPlane) : NormPlane :=
  (a*v.1+b*v.2,c*v.1+d*v.2)

theorem norm_plane_transpose_pair (a b c d : ℝ) (x v : NormPlane) :
    normDot x (normPlaneAct a b c d v)=normDot (normPlaneAct a c b d x) v := by
  unfold normDot normPlaneAct
  ring

theorem norm_plane_squared_rotation_pair (a b c d κ : ℝ) (x v : NormPlane)
    (h : ∀ z,normPlaneAct a b c d (normPlaneAct a b c d z)=(-κ) • z) :
    normDot (normPlaneAct a c b d x) (normPlaneAct a b c d v)= -κ*normDot x v := by
  rw [←norm_plane_transpose_pair,h]
  unfold normDot
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem killingTail_actual_twist_multiplier_divergence
    (D G c : NormPlane→ℝ) (X R : NormPlane→NormPlane) (p : NormPlane)
    (hD : DifferentiableAt ℝ D p) (hG : DifferentiableAt ℝ G p)
    (hc : DifferentiableAt ℝ c p) (hX : DifferentiableAt ℝ X p)
    (a b a' b' : ℝ)
    (hsq : ∀ z,normPlaneAct a b a' b' (normPlaneAct a b a' b' z)=(-(c p)) • z)
    (hXval : X p=normPlaneAct a a' b b' p)
    (hMix : normGrad D p=normPlaneAct a b a' b' (normGrad G p)+R p) :
    normDiv (fun y=>(D y^2-c y*G y^2) • y-(2*D y*G y) • X y) p =
      2*D p^2-G p^2*normDiv (fun y=>c y • y) p-
      2*D p*G p*normDiv X p+2*normDot (D p • p-G p • X p) (R p) := by
  let f : NormPlane→ℝ := fun y=>D y*D y-c y*(G y*G y)
  let g : NormPlane→ℝ := fun y=>(2*D y)*G y
  have d1 : DifferentiableAt ℝ (fun y=>D y*D y) p := hD.mul hD
  have d2 : DifferentiableAt ℝ (fun y=>G y*G y) p := hG.mul hG
  have d3 : DifferentiableAt ℝ (fun y=>c y*(G y*G y)) p := hc.mul d2
  have df : DifferentiableAt ℝ f p := d1.sub d3
  have d2D : DifferentiableAt ℝ (fun y=>2*D y) p := (differentiableAt_const (2:ℝ)).mul hD
  have dg : DifferentiableAt ℝ g p := d2D.mul hG
  have di : DifferentiableAt ℝ (id : NormPlane→NormPlane) p := differentiableAt_id
  have T₁ : normDiv (fun y=>f y • y-g y • X y) p=
      normDot (normGrad f p) p+f p*2-(normDot (normGrad g p) (X p)+g p*normDiv X p) := by
    have A : DifferentiableAt ℝ (fun y=>f y • y) p := df.smul di
    have B : DifferentiableAt ℝ (fun y=>g y • X y) p := dg.smul hX
    rw [norm_div_sub A B]
    change normDiv (fun y=>f y • id y) p-normDiv (fun y=>g y • X y) p=_
    rw [norm_div_smul df di,norm_div_smul dg hX,norm_div_id]
    rfl
  have T₂ : normGrad f p=
      ((2*D p) • normGrad D p)-
        (c p • ((2*G p) • normGrad G p)+(G p*G p) • normGrad c p) := by
    unfold f
    rw [norm_grad_sub d1 d3,
      norm_grad_mul (f:=D) (g:=D) hD hD,
      norm_grad_mul (f:=c) (g:=fun y=>G y*G y) hc d2,
      norm_grad_mul (f:=G) (g:=G) hG hG]
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> ring
  have Z : normGrad (fun _:NormPlane=>(2:ℝ)) p=0 := by simp [normGrad]
  have T₃ : normGrad g p= (2*D p) • normGrad G p+(2*G p) • normGrad D p := by
    unfold g
    rw [norm_grad_mul (f:=fun y=>2*D y) (g:=G) d2D hG,
      norm_grad_mul (f:=fun _=>2) (g:=D) (differentiableAt_const _) hD,Z,smul_zero,add_zero]
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> ring
  have T₄ : normDiv (fun y=>c y • y) p=normDot (normGrad c p) p+c p*2 := by
    change normDiv (fun y=>c y • id y) p=_
    rw [norm_div_smul hc di,norm_div_id]
    rfl
  have K₁ : normDot p (normPlaneAct a b a' b' (normGrad G p))=normDot (X p) (normGrad G p) := by
    rw [hXval,norm_plane_transpose_pair]
  have K₂ : normDot (X p) (normPlaneAct a b a' b' (normGrad G p))=-(c p)*normDot p (normGrad G p) := by
    rw [hXval]
    exact norm_plane_squared_rotation_pair a b a' b' (c p) p (normGrad G p) hsq
  simp only [pow_two]
  change normDiv (fun y=>f y • y-g y • X y) p=_
  rw [T₁,T₂,T₃,T₄,hMix]
  unfold normDot at K₁ K₂ ⊢
  simp only [f,g,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  linear_combination (2*D p)*K₁-(2*G p)*K₂

end
end EMClassification
#print axioms EMClassification.norm_plane_squared_rotation_pair
#print axioms EMClassification.killingTail_actual_twist_multiplier_divergence
