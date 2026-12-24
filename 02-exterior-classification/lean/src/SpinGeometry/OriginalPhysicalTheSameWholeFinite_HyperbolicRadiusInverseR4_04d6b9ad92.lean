import C30RSeatSpin.OriginalPhysicalTheSameFiniteCorotatingMeridianSuppliesOneLiteralOpenRegularCollarOnTheActualOrbitR3
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A bounded actual corotating roof and its strictly positive radial
derivative give a whole-radius inverse continuous jointly in the original
material angle. The inverse approaches the same zero face and no angular
diffeomorphism at that face is assumed. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem c30rTod2_the_same_whole_bounded_finite_roof_supplies_one_continuous_inverse_of_its_actual_hyperbolic_radial_coordinate
    {Y:Type*}[TopologicalSpace Y](h:ℝ×Y→ℝ)(κ B d:ℝ)(dp:0<d):
    let U:=Ioo (0:ℝ) d×ˢ(univ:Set Y)
    let X:=fun p:ℝ×Y=>p.1*Real.cosh (κ*h p)
    ContinuousOn h U →
    (∀p∈U,h p∈Icc (-B) B ∧
       ∃D>0,HasDerivAt (fun r:ℝ=>X (r,p.2)) D p.1) →
    ContinuousOn X U ∧ (∀p∈U,p.1≤X p) ∧
    ∃v:ℝ×Y→ℝ,ContinuousOn v U ∧
      ∀p∈U,v p∈Ioo (0:ℝ) d ∧ v p≤p.1 ∧ X (v p,p.2)=p.1 ∧
        ∀r∈Ioo (0:ℝ) d,X (r,p.2)=p.1 → r=v p:=by
  classical
  intro U X hc known
  have cc:Continuous (fun t:ℝ=>Real.cosh t):=by
    simp only [Real.cosh_eq]
    exact (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)).div_const 2
  have Xc:ContinuousOn X U:=continuous_fst.continuousOn.mul
    (cc.comp_continuousOn (continuousOn_const.mul hc))
  have lower(p:ℝ×Y)(pU:p∈U):p.1≤X p:=by
    change p.1≤p.1*Real.cosh (κ*h p)
    let a:=κ*h p
    have ap:0<Real.exp a:=Real.exp_pos _
    have a1:Real.exp a*Real.exp (-a)=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    have non:0≤Real.exp a+Real.exp (-a)-2:=by
      have q:0≤Real.exp a*(Real.exp a+Real.exp (-a)-2):=by
        nlinarith only [a1,sq_nonneg (Real.exp a-1)]
      by_contra! bad
      exact (not_lt_of_ge q) (mul_neg_of_pos_of_neg ap bad)
    have one:1≤Real.cosh a:=by rw [Real.cosh_eq];linarith only [non]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one pU.1.1.le
  let C:=Real.exp (|κ| * B)
  have Cp:0<C:=Real.exp_pos _
  have upper(p:ℝ×Y)(pU:p∈U):X p≤p.1*C:=by
    have ab:|h p|≤B:=abs_le.mpr (known p pU).1
    have ap:|κ*h p| ≤ |κ| * B:=by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ab (abs_nonneg _)
    have u:Real.exp (κ*h p)≤C:=Real.exp_le_exp.mpr ((le_abs_self _).trans ap)
    have v:Real.exp (-(κ*h p))≤C:=Real.exp_le_exp.mpr ((neg_le_abs _).trans ap)
    have bound:Real.cosh (κ*h p)≤C:=by
      rw [Real.cosh_eq]
      linarith only [u,v]
    exact mul_le_mul_of_nonneg_left bound pU.1.1.le
  have rail(y:Y):ContinuousOn (fun r:ℝ=>X (r,y)) (Ioo (0:ℝ) d):=
    Xc.comp ((continuous_id.prodMk continuous_const).continuousOn)
      (fun r hr=>⟨hr,mem_univ y⟩)
  have grow(y:Y):StrictMonoOn (fun r:ℝ=>X (r,y)) (Ioo (0:ℝ) d):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (rail y)
    intro r hr
    have rr:r∈Ioo (0:ℝ) d:=by rwa [isOpen_Ioo.interior_eq] at hr
    obtain ⟨D,Dp,hD⟩:=(known (r,y) ⟨rr,mem_univ _⟩).2
    change 0<deriv (fun r:ℝ=>X (r,y)) r
    rw [hD.deriv]
    exact Dp
  have existsR(p:↥U):∃a∈Ioo (0:ℝ) d,X (a,p.val.2)=p.val.1:=by
    let x:=p.val.1
    let y:=p.val.2
    have xp:0<x:=p.property.1.1
    have xd:x<d:=p.property.1.2
    let a:=min (x/2) (x/(2*C))
    let b:=(x+d)/2
    have a0:0<a:=lt_min (half_pos xp) (div_pos xp (mul_pos (by norm_num) Cp))
    have ah:a≤x/2:=min_le_left _ _
    have xa:a<x:=ah.trans_lt (half_lt_self xp)
    have xb:x<b:=by dsimp only [b];linarith only [xd]
    have bd:b<d:=by dsimp only [b];linarith only [xd]
    have ahd:a∈Ioo (0:ℝ) d:=⟨a0,xa.trans xd⟩
    have bhd:b∈Ioo (0:ℝ) d:=⟨xp.trans xb,bd⟩
    have ua:X (a,y)≤x:=calc
      _≤a*C:=upper (a,y) ⟨ahd,mem_univ _⟩
      _≤(x/(2*C))*C:=mul_le_mul_of_nonneg_right (min_le_right _ _) Cp.le
      _=x/2:=by field_simp [Cp.ne']
      _≤x:=(half_lt_self xp).le
    have ub:x≤X (b,y):=xb.le.trans (lower (b,y) ⟨bhd,mem_univ _⟩)
    have interval:Icc a b⊆Ioo (0:ℝ) d:=fun r rr=>⟨a0.trans_le rr.1,rr.2.trans_lt bd⟩
    obtain ⟨r,rr,rX⟩:=intermediate_value_Icc ((xa.trans xb).le) ((rail y).mono interval) (show x∈Icc (X (a,y)) (X (b,y)) from ⟨ua,ub⟩)
    exact ⟨r,interval rr,rX⟩
  let v(p:ℝ×Y):ℝ:=if hp:p∈U then (existsR ⟨p,hp⟩).choose else 0
  have root(p:ℝ×Y)(hp:p∈U):v p∈Ioo (0:ℝ) d ∧ X (v p,p.2)=p.1:=by
    unfold v
    rw [dif_pos hp]
    exact (existsR ⟨p,hp⟩).choose_spec
  have Uo:IsOpen U:=isOpen_Ioo.prod isOpen_univ
  have slice(a:ℝ)(aa:a∈Ioo (0:ℝ) d):Continuous (fun p:ℝ×Y=>X (a,p.2)):=by
    apply continuousOn_univ.mp
    exact Xc.comp ((continuous_const.prodMk continuous_snd).continuousOn)
      (fun p _=>⟨aa,mem_univ _⟩)
  refine ⟨Xc,lower,v,?_,?_⟩
  · intro p hp
    apply ContinuousAt.continuousWithinAt
    change Tendsto v (𝓝 p) (𝓝 (v p))
    apply tendsto_order.mpr
    refine ⟨?_,?_⟩
    · intro b lb
      have vp:=root p hp
      obtain ⟨a,ha,ab⟩:=exists_between (max_lt_iff.mpr ⟨lb,vp.1.1⟩ : max b 0<v p)
      have a0:0<a:=(le_max_right b 0).trans_lt ha
      have aa:a∈Ioo (0:ℝ) d:=⟨a0,ab.trans vp.1.2⟩
      have cut:X (a,p.2)<p.1:=(grow p.2 aa vp.1 ab).trans_eq vp.2
      filter_upwards [Uo.mem_nhds hp,(slice a aa).continuousAt.eventually_lt continuous_fst.continuousAt cut] with q hq qlt
      have rq:=root q hq
      have av:a<v q:=by
        by_contra! bad
        exact (not_lt_of_ge ((grow q.2).monotoneOn rq.1 aa bad)) (qlt.trans_eq rq.2.symm)
      exact ((le_max_left b 0).trans_lt ha).trans av
    · intro b bl
      have vp:=root p hp
      obtain ⟨a,ha,ab⟩:=exists_between (lt_min bl vp.1.2 : v p<min b d)
      have aa:a∈Ioo (0:ℝ) d:=⟨vp.1.1.trans ha,ab.trans_le (min_le_right _ _)⟩
      have cut:p.1<X (a,p.2):=vp.2.symm.trans_lt (grow p.2 vp.1 aa ha)
      filter_upwards [Uo.mem_nhds hp,continuous_fst.continuousAt.eventually_lt (slice a aa).continuousAt cut] with q hq qlt
      have rq:=root q hq
      have av:v q<a:=by
        by_contra! bad
        exact (not_lt_of_ge ((grow q.2).monotoneOn aa rq.1 bad)) (rq.2.trans_lt qlt)
      exact av.trans (ab.trans_le (min_le_left _ _))
  · intro p hp
    have r:=root p hp
    exact ⟨r.1,(lower (v p,p.2) ⟨r.1,mem_univ _⟩).trans_eq r.2,r.2,
      fun m mm me=>(grow p.2).injOn mm r.1 (me.trans r.2.symm)⟩

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_the_same_whole_bounded_finite_roof_supplies_one_continuous_inverse_of_its_actual_hyperbolic_radial_coordinate
