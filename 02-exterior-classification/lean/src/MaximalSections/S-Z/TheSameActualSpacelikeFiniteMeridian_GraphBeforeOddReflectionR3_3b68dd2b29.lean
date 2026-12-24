import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TOD4_TOD5_GRAPH_ACTUAL_EACH_COROTATING_STRIP_SMOOTHLY_REGRAPHS_SAME_BOUNDED_HEIGHT_R3

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ang" => (ℝ×ℝ)
local notation "E" => (ℝ×(ℝ×Ang))

/-- This is the finite positive old graph, not the artificial
compact fill. Its three actual tangent legs lie in the signed
Lorentz room. The radial leg cannot have zero regular spatial
component because the hyperbolic product knows the same true
physical radius. -/
theorem c30rTod5_the_same_finite_spacelike_meridian_regraphs_in_its_own_regular_radius_on_a_whole_positive_half_room
    (O:Set Ang)(Oo:IsOpen O)(δ B:ℝ)(δp:0<δ)(B₀:0≤B)
    (t:ℝ×Ang→ℝ)(G:E→E→L[ℝ]E→L[ℝ]ℝ):
    let U:Set (ℝ×Ang):=Ioo (0:ℝ) δ ×ˢ O
    let X:=fun p:ℝ×Ang=>p.1*Real.cosh (t p)
    let W:=fun p:ℝ×Ang=>p.1*Real.sinh (t p)
    let dX:=fun p:ℝ×Ang=>deriv (fun a=>X (a,p.2)) p.1
    let dW:=fun p:ℝ×Ang=>deriv (fun a=>W (a,p.2)) p.1
    let A:=fun p:ℝ×Ang=>(W p,X p,p.2)
    let C:=fun p:ℝ×Ang=>(dW p,dX p,(0:Ang))
    let e₀:E:=(1,0,0)
    ContDiffOn ℝ ∞ t U →
    (∀p∈U,|t p|≤B) →
    (∀p∈U,G (A p) e₀ e₀<0) →
    (∀p∈U,0≤G (A p) (C p) (C p)) →
    let V:Set (ℝ×Ang):=Ioo (0:ℝ) (δ/2)×ˢO
    ∃ρ w:ℝ×Ang→ℝ,ContDiffOn ℝ ∞ ρ V ∧ ContDiffOn ℝ ∞ w V ∧
      (∀p∈V,(ρ p,p.2)∈U ∧ X (ρ p,p.2)=p.1 ∧ w p=W (ρ p,p.2) ∧
        |w p|≤(1-Real.exp (-2*B))*p.1 ∧
        ∀a∈Ioo (0:ℝ) δ,X (a,p.2)=p.1→a=ρ p) ∧
      (∀p∈U,0<dX p) :=by
  classical
  intro U X W dX dW A C e₀ ts bound time tangent V
  have Uo:IsOpen U:=isOpen_Ioo.prod Oo
  have Vo:IsOpen V:=isOpen_Ioo.prod Oo
  have ex:ContDiffOn ℝ ∞ (fun p=>Real.exp (t p)) U:=Real.contDiff_exp.comp_contDiffOn ts
  have exn:ContDiffOn ℝ ∞ (fun p=>Real.exp (-(t p))) U:=Real.contDiff_exp.comp_contDiffOn ts.neg
  have Xs:ContDiffOn ℝ ∞ X U:=by
    simpa only [X,Real.cosh_eq] using contDiff_fst.contDiffOn.mul ((ex.add exn).div_const 2)
  have Ws:ContDiffOn ℝ ∞ W U:=by
    simpa only [W,Real.sinh_eq] using contDiff_fst.contDiffOn.mul ((ex.sub exn).div_const 2)
  have one (f:ℝ×Ang→ℝ)(fs:ContDiffOn ℝ ∞ f U)(z:Ang)(Z:z∈O):
      ContDiffOn ℝ ∞ (fun a=>f (a,z)) (Ioo (0:ℝ) δ):=
    fs.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ P=>⟨P,Z⟩)
  have diff (f:ℝ×Ang→ℝ)(fs:ContDiffOn ℝ ∞ f U)(p:ℝ×Ang)(P:p∈U):
      HasDerivAt (fun a=>f (a,p.2)) (deriv (fun a=>f (a,p.2)) p.1) p.1:=
    (((one f fs p.2 P.2).contDiffAt (isOpen_Ioo.mem_nhds P.1)).differentiableAt (by simp)).hasDerivAt
  have identity (p:ℝ×Ang):X p*X p-W p*W p=p.1*p.1:=by
    change (p.1*Real.cosh (t p))*(p.1*Real.cosh (t p))-
      (p.1*Real.sinh (t p))*(p.1*Real.sinh (t p))=p.1*p.1
    calc
      _=p.1^2*(Real.cosh (t p)^2-Real.sinh (t p)^2):=by ring
      _=_:=by rw [Real.cosh_sq_sub_sinh_sq,mul_one,pow_two]
  have nz (p:ℝ×Ang)(P:p∈U):dX p≠0:=by
    intro Z
    have x:=diff X Xs p P
    have w:=diff W Ws p P
    have h:HasDerivAt (fun a:ℝ=>a*a) (dX p*X p+X p*dX p-(dW p*W p+W p*dW p)) p.1:=
      ((x.mul x).sub (w.mul w)).congr_of_eventuallyEq
        (Eventually.of_forall (fun a=>(identity (a,p.2)).symm))
    have h':=h.unique ((hasDerivAt_id p.1).mul (hasDerivAt_id p.1))
    have hp:0<p.1:=P.1.1
    have dw:dW p≠0:=by
      intro K
      simp only [Z,K,zero_mul,mul_zero,zero_add,sub_self,id_eq,one_mul,mul_one] at h'
      linarith only [hp,h']
    have v:C p=dW p • e₀:=by simp [C,e₀,Z]
    have sq:G (A p) (C p) (C p)=(dW p)^2*G (A p) e₀ e₀:=by
      rw [v]
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    exact (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero dw) (time p P)).not_ge (sq ▸ tangent p P)
  have size(p:ℝ×Ang)(P:p∈U):p.1≤X p ∧ X p≤Real.exp B*p.1:=by
    have tB:=abs_le.mp (bound p P)
    have hp:0<p.1:=P.1.1
    constructor
    · change p.1≤p.1*Real.cosh (t p)
      have z:1≤Real.cosh (t p):=by
        rw [Real.cosh_eq]
        apply (le_div_iff₀ (by norm_num : 0<(2:ℝ))).mpr
        rw [one_mul]
        by_contra! b
        have a:=mul_lt_mul_of_pos_right b (Real.exp_pos (t p))
        have z:Real.exp (-(t p))*Real.exp (t p)=1:=by
          rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
        rw [add_mul,z] at a
        nlinarith only [a,sq_nonneg (Real.exp (t p)-1)]
      have h:=mul_le_mul_of_nonneg_left z hp.le
      rwa [mul_one] at h
    · change p.1*Real.cosh (t p)≤_
      rw [mul_comm (Real.exp B)]
      apply mul_le_mul_of_nonneg_left _ hp.le
      rw [Real.cosh_eq]
      have h₁:=Real.exp_le_exp.mpr tB.2
      have h₂:=Real.exp_le_exp.mpr (show -(t p)≤B by linarith only [tB.1])
      linarith only [h₁,h₂]
  have dp(p:ℝ×Ang)(P:p∈U):0<dX p:=by
    by_contra! N
    have dneg:dX p<0:=lt_of_le_of_ne N (nz p P)
    have cs:=one X Xs p.2 P.2
    let f:=fun a=>X (a,p.2)
    have dc:ContinuousOn (deriv f) (Ioo (0:ℝ) δ):=
      (cs.deriv_of_isOpen isOpen_Ioo (m:=1) (by simp)).continuousOn
    have all (a:ℝ)(A:a∈Ioo (0:ℝ) δ):deriv f a<0:=by
      by_contra! h
      obtain ⟨x,hx,e⟩:=(isPreconnected_Ioo.image (deriv f) dc).Icc_subset
        (mem_image_of_mem (deriv f) P.1) (mem_image_of_mem (deriv f) A) ⟨dneg.le,h⟩
      exact nz (x,p.2) ⟨hx,P.2⟩ e
    have anti:StrictAntiOn f (Ioo (0:ℝ) δ):=
      strictAntiOn_of_deriv_neg (convex_Ioo _ _) cs.continuousOn
        (fun a ha=>all a (by simpa only [isOpen_Ioo.interior_eq] using ha))
    let a:=p.1/(Real.exp B+2)
    have ap:0<a:=div_pos P.1.1 (by positivity)
    have hlt:a<p.1:=by
      apply (div_lt_iff₀ (by positivity : 0<Real.exp B+2)).2
      nlinarith only [P.1.1,Real.exp_pos B,mul_pos P.1.1 (Real.exp_pos B)]
    have aI:a∈Ioo (0:ℝ) δ:=⟨ap,hlt.trans P.1.2⟩
    have rev:=anti aI P.1 hlt
    have low:Real.exp B*a < p.1:=by
      change Real.exp B*(p.1/(Real.exp B+2))<p.1
      rw [←mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0<Real.exp B+2)).2
      ring_nf
      linarith only [P.1.1]
    have h₁: p.1≤X p:=(size p P).1
    have h₂:X (a,p.2)≤Real.exp B*a:=(size (a,p.2) ⟨aI,P.2⟩).2
    exact ((h₂.trans_lt low).trans_le h₁).not_gt rev
  have mono (y:Ang)(Y:y∈O):StrictMonoOn (fun a=>X (a,y)) (Ioo (0:ℝ) δ):=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (one X Xs y Y).continuousOn
      (fun a ha=>dp (a,y) ⟨by simpa only [isOpen_Ioo.interior_eq] using ha,Y⟩)
  have root(p:ℝ×Ang)(P:p∈V):∃!a:ℝ,a∈Ioo (0:ℝ) δ ∧ X (a,p.2)=p.1:=by
    let b:=δ/2
    have bI:b∈Ioo (0:ℝ) δ:=by constructor <;> dsimp only [b] <;> linarith only [δp]
    let a:=p.1/(Real.exp B+2)
    have ap:0<a:=div_pos P.1.1 (by positivity)
    have hlt:a<p.1:=by
      apply (div_lt_iff₀ (by positivity : 0<Real.exp B+2)).2
      nlinarith only [P.1.1,Real.exp_pos B,mul_pos P.1.1 (Real.exp_pos B)]
    have ab:a<b:=hlt.trans P.1.2
    have aI:a∈Ioo (0:ℝ) δ:=⟨ap,ab.trans bI.2⟩
    have stops:Icc a b⊆Ioo (0:ℝ) δ:=fun x X=>⟨ap.trans_le X.1,X.2.trans_lt bI.2⟩
    have low:X (a,p.2)<p.1:=(size (a,p.2) ⟨aI,P.2⟩).2.trans_lt (by
      change Real.exp B*(p.1/(Real.exp B+2))<p.1
      rw [←mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0<Real.exp B+2)).2
      ring_nf
      linarith only [P.1.1])
    have hi:p.1<X (b,p.2):=P.1.2.trans_le (size (b,p.2) ⟨bI,P.2⟩).1
    obtain ⟨s,sr,sv⟩:=intermediate_value_Icc ab.le ((one X Xs p.2 P.2).continuousOn.mono stops) ⟨low.le,hi.le⟩
    refine ⟨s,⟨stops sr,sv⟩,?_⟩
    intro u U
    exact (mono p.2 P.2).injOn U.1 (stops sr) (U.2.trans sv.symm)
  let ρ(p:ℝ×Ang):=if P:p∈V then Classical.choose (ExistsUnique.exists (root p P)) else 0
  have exactR(p:ℝ×Ang)(P:p∈V):ρ p∈Ioo (0:ℝ) δ ∧ X (ρ p,p.2)=p.1:=by
    simpa only [ρ,dite_eq_left P] using Classical.choose_spec (ExistsUnique.exists (root p P))
  have unique(p:ℝ×Ang)(P:p∈V)(a:ℝ)(ar:a∈Ioo (0:ℝ) δ)(av:X (a,p.2)=p.1):a=ρ p:=
    ExistsUnique.unique (root p P) ⟨ar,av⟩ (exactR p P)
  let F:((ℝ×Ang)×ℝ)→ℝ:=fun p=>X (p.2,p.1.2)-p.1.1
  have Fs:ContDiffOn ℝ ∞ F (V×ˢIoo (0:ℝ) δ):=
    (Xs.comp ((contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn)
      (fun _ h=>⟨h.2,h.1.2⟩)).sub (contDiff_fst.comp contDiff_fst).contDiffOn
  have FI(p:ℝ×Ang)(P:p∈V):ContDiffAt ℝ ∞ F (p,ρ p):=
    Fs.contDiffAt ((Vo.prod isOpen_Ioo).mem_nhds ⟨P,(exactR p P).1⟩)
  have FP(p:ℝ×Ang)(P:p∈V):0<fderiv ℝ F (p,ρ p) (0,1):=by
    let L:ℝ→L[ℝ]((ℝ×Ang)×ℝ):=ContinuousLinearMap.inr ℝ (ℝ×Ang) ℝ
    have J:HasFDerivAt (fun a:ℝ=>(p,a)) L (ρ p):=by
      have h:HasFDerivAt (fun a:ℝ=>(p,0)+L a) L (ρ p):=L.hasFDerivAt.const_add _
      exact h.congr_of_eventuallyEq (Eventually.of_forall (fun a=>by simp [L]))
    have f:=(((FI p P).differentiableAt (by simp)).hasFDerivAt.comp (ρ p) J).hasDerivAt
    have D:= (diff X Xs (ρ p,p.2) ⟨(exactR p P).1,P.2⟩).sub_const p.1
    have de:fderiv ℝ F (p,ρ p) (0,1)=dX (ρ p,p.2):=f.unique D
    rw [de]
    exact dp (ρ p,p.2) ⟨(exactR p P).1,P.2⟩
  have ρs:ContDiffOn ℝ ∞ ρ V:=
    actualGraph_unique_true_corotating_contact_is_smooth_over_its_same_receiving_strip F ρ V Vo 0 δ
      (fun p P=>(exactR p P).1) FI (fun p P=>sub_eq_zero.mpr (exactR p P).2)
      (fun p P a I q=>unique p P a I (sub_eq_zero.mp q)) FP
  let w:ℝ×Ang→ℝ:=fun p=>W (ρ p,p.2)
  have ws:ContDiffOn ℝ ∞ w V:=Ws.comp (ρs.prodMk contDiff_snd.contDiffOn)
    (fun p P=>⟨(exactR p P).1,P.2⟩)
  refine ⟨ρ,w,ρs,ws,?_,dp⟩
  intro p P
  have ar:ρ p∈Ioo (0:ℝ) δ:=(exactR p P).1
  have et:X (ρ p,p.2)=p.1:=(exactR p P).2
  refine ⟨⟨ar,P.2⟩,et,rfl,?_,unique p P⟩
  let z:=t (ρ p,p.2)
  have tb:=abs_le.mp (bound (ρ p,p.2) ⟨ar,P.2⟩)
  have e₁:=Real.exp_le_exp.mpr (show -B≤z from tb.1)
  have e₂:=Real.exp_le_exp.mpr (show -B≤ -z by linarith only [tb.2])
  have e₃:=Real.exp_le_exp.mpr (show z≤B from tb.2)
  have e₄:=Real.exp_le_exp.mpr (show -z≤B by linarith only [tb.1])
  have absS:|Real.sinh z|≤Real.cosh z-Real.exp (-B):=by
    rw [abs_le,Real.sinh_eq,Real.cosh_eq]
    constructor <;> linarith only [e₁,e₂]
  have cos:Real.cosh z≤Real.exp B:=by rw [Real.cosh_eq];linarith only [e₃,e₄]
  have mult:=mul_le_mul_of_nonneg_left cos (Real.exp_pos (-2*B)).le
  rw [←Real.exp_add,show -2*B+B= -B by ring] at mult
  have h:|Real.sinh z|≤(1-Real.exp (-2*B))*Real.cosh z:=by
    rw [sub_mul,one_mul]
    linarith only [absS,mult]
  change |ρ p*Real.sinh z|≤_
  rw [abs_mul,abs_of_pos ar.1,←et]
  calc
    _≤ρ p*((1-Real.exp (-2*B))*Real.cosh z):=mul_le_mul_of_nonneg_left h ar.1.le
    _=_:=by change _=(1-Real.exp (-2*B))*(ρ p*Real.cosh z);ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_finite_spacelike_meridian_regraphs_in_its_own_regular_radius_on_a_whole_positive_half_room
