import C30RSeatEndsCornerProductRadiusCoversOneWholePositiveRoom
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Set Function Filter Topology
open scoped ContDiff Topology
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- On an actual spacelike double graph B=b(A,y), invert s=A*B at
each positive point.  The root and logarithmic clock are jointly C¹ in
these physical coordinates. For fixed y their exact logarithmic slope
is (B−A b_A)/(B+A b_A); in particular its absolute value is <1 even
at angles where the boundary changes from one horizon to the other.
No derivative or bounded trace of the logarithmic clock at s=0 is used. -/
theorem the_positive_normal_product_root_on_a_real_section_has_its_own_joint_smooth_germ_and_the_exact_strict_logarithmic_height_velocity_at_each_positive_angle
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y][CompleteSpace Y]
    (b:ℝ×Y→ℝ)(a:ℝ)(y:Y)(ap:0<a)(bp:0<b (a,y))(bs:ContDiffAt ℝ 1 b (a,y))
    (dbpos:0<fderiv ℝ b (a,y) (1,0)):
    let B:=b (a,y);let d:=fderiv ℝ b (a,y) (1,0);let s:=a*B;let p:ℝ×Y:=(s,y)
    ∃A:ℝ×Y→ℝ,A p=a ∧ ContDiffAt ℝ 1 A p ∧
      (∀ᶠ z:(ℝ×Y)×ℝ in 𝓝 (p,a), z.2*b (z.2,z.1.2)=z.1.1 ↔ A z.1=z.2) ∧
      let t:=fun z:ℝ×Y=>Real.log (A z)-Real.log (b (A z,z.2))
      ContDiffAt ℝ 1 t p ∧ s*fderiv ℝ t p (1,0)=(B-a*d)/(B+a*d) ∧
        |s*fderiv ℝ t p (1,0)|<1:=by
  intro B d s p
  let X:=ℝ×Y
  let q:X×ℝ:=(p,a)
  let E:=fun z:X×ℝ=>(z.2,z.1.2)
  let F:=fun z:X×ℝ=>z.2*b (E z)-z.1.1
  have e0:E q=(a,y):=rfl
  have fs:ContDiffAt ℝ 1 F q:=by
    exact (contDiffAt_snd.mul (bs.comp (f:=E) q (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst)))).sub (contDiffAt_fst.comp _ contDiffAt_fst)
  have f0:F q=0:=sub_self _
  let m:=B+a*d
  have ad:0<a*d:=mul_pos ap dbpos
  have mp:0<m:=add_pos bp ad
  have fscalar:HasDerivAt (fun u:ℝ=>F (p,u)) m a:=by
    have f:HasDerivAt (fun u:ℝ=>b (u,y)) d a:=(bs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' a).prodMk (hasDerivAt_const _ y))
    change HasDerivAt (fun u:ℝ=>u*b (u,y)-s) (B+a*d) a
    have zz:=((hasDerivAt_id' a).mul f).sub_const s
    change HasDerivAt (fun x:ℝ=>x*b (x,y)-s) (1*b (a,y)+a*d) a at zz
    rw [one_mul] at zz
    exact zz
  have v:fderiv ℝ F q (0,1)=m:=HasDerivAt.unique
    ((fs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_const a p).prodMk (hasDerivAt_id' a))) fscalar
  let L:=m • ContinuousLinearMap.id ℝ ℝ
  let J:=m⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let I:ℝ≃L[ℝ]ℝ:=ContinuousLinearEquiv.equivOfInverse L J (fun x=>by change m⁻¹*(m*x)=x;field_simp [mp.ne']) (fun x=>by change m*(m⁻¹*x)=x;field_simp [mp.ne'])
  have col:(fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ X ℝ)=L:=by
    apply ContinuousLinearMap.ext
    intro u
    change fderiv ℝ F q (0,u)=m*u
    rw [show ((0,u):X×ℝ)=u • ((0,1):X×ℝ) by simp,map_smul,smul_eq_mul,v,mul_comm]
  have iv:((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ X ℝ)).IsInvertible:=by rw [col];exact ⟨I,rfl⟩
  let A:=fs.implicitFunction (by decide) iv
  have sm:ContDiffAt ℝ 1 A p:=fs.contDiffAt_implicitFunction _ _
  have graph:∀ᶠ z in 𝓝 q,F z=F q ↔ A z.1=z.2:=fs.eventually_apply_eq_iff_implicitFunction _ _
  have ar:A p=a:=graph.self_of_nhds.mp rfl
  have laws:∀ᶠ z:X×ℝ in 𝓝 (p,a),z.2*b (z.2,z.1.2)=z.1.1↔A z.1=z.2:=by
    filter_upwards [graph] with z g
    rw [f0] at g
    exact sub_eq_zero.symm.trans g
  have q0:(p,A p)=q:=Prod.ext rfl ar
  have fly:Tendsto (fun z:X=>(z,A z)) (𝓝 p) (𝓝 q):=q0 ▸ (continuousAt_id.prodMk sm.continuousAt).tendsto
  have prod:∀ᶠ z:X in 𝓝 p,A z*b (A z,z.2)=z.1:=(fly.eventually laws).mono (fun _ h=>h.mpr rfl)
  let u:=fderiv ℝ A p (1,0)
  have D:HasDerivAt (fun k:ℝ=>A (k,y)) u s:=(sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))
  have both:HasDerivAt (fun k:ℝ=>(A (k,y),y)) ((u,0):ℝ×Y) s:=D.prodMk (hasDerivAt_const s y)
  have equal:(A (s,y),y)=(a,y):=Prod.ext ar rfl
  have db:HasDerivAt (fun k:ℝ=>b (A (k,y),y)) (u*d) s:=by
    have c:HasDerivAt (fun k:ℝ=>b (A (k,y),y)) (fderiv ℝ b (a,y) (u,0)) s:=
      (show HasFDerivAt b (fderiv ℝ b (a,y)) (A (s,y),y) from equal.symm ▸ (bs.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt s both
    rwa [show ((u,0):ℝ×Y)=u • ((1,0):ℝ×Y) by simp,map_smul,smul_eq_mul] at c
  have pair:Continuous (fun k:ℝ=>(k,y)):=continuous_id.prodMk continuous_const
  have actual:(fun k:ℝ=>A (k,y)*b (A (k,y),y))=ᶠ[𝓝 s] id:=(pair.tendsto s).eventually prod
  have der:HasDerivAt id (u*B+a*(u*d)) s:=by
    have comb:=D.mul db
    rw [equal,ar] at comb
    exact comb.congr_of_eventuallyEq actual.symm
  have inv:u*m=1:=by rw [←der.unique (hasDerivAt_id' s)];dsimp only [m];ring
  let t:=fun z:X=>Real.log (A z)-Real.log (b (A z,z.2))
  have ne1:A p≠0:=by rw [ar];exact ap.ne'
  have ne2:b (A p,p.2)≠0:=by rw [ar];exact bp.ne'
  have cs:ContDiffAt ℝ 1 b (A p,p.2):=equal.symm ▸ bs
  have ts:ContDiffAt ℝ 1 t p:=(sm.log ne1).sub ((cs.comp p (sm.prodMk contDiffAt_snd)).log ne2)
  have explicit:HasDerivAt (fun k:ℝ=>t (k,y)) (u/a-(u*d)/B) s:=by
    have x:=D.log ne1;have z:=db.log ne2
    rw [ar] at x;rw [equal] at z
    exact x.sub z
  have nat:HasDerivAt (fun k:ℝ=>t (k,y)) (fderiv ℝ t p (1,0)) s:=by
    have tt:HasFDerivAt t (fderiv ℝ t p) (s,y):=(ts.differentiableAt (by simp)).hasFDerivAt
    exact tt.comp_hasDerivAt (f:=fun k:ℝ=>(k,y)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))
  have native:=nat.unique explicit
  have formula:s*fderiv ℝ t p (1,0)=(B-a*d)/m:=by
    rw [native,eq_div_iff mp.ne'];dsimp only [s]
    calc
      a*B*(u/a-u*d/B)*m=((u/a*a)*B-(u*d/B*B)*a)*m:=by ring
      _=(B-a*d)*(u*m):=by rw [div_mul_cancel₀ _ ap.ne',div_mul_cancel₀ _ (show B≠0 from bp.ne')];ring
      _=B-a*d:=by rw [inv,mul_one]
  refine ⟨A,ar,sm,laws,ts,formula,?_⟩
  rw [formula,abs_div,abs_of_pos mp,div_lt_one mp,abs_lt];dsimp only [m];constructor <;> linarith
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_normal_product_root_on_a_real_section_has_its_own_joint_smooth_germ_and_the_exact_strict_logarithmic_height_velocity_at_each_positive_angle
