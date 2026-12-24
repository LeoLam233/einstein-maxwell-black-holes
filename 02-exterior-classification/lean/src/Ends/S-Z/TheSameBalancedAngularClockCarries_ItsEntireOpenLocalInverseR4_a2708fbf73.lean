import C30RSeatEndsTheActualObserverNormalizedNormalExponentialOfOneCompactMaterialCornerBodyHasAUniformSignedSquareOfPhysicalFourDimensionalLocalInversesR3
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Set Filter Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option maxHeartbeats 0

/-- The actual moving clock already certifies unbounded expansion in
the chosen nonconstant observer gauge.  No common angular period, fixed
angular point, or constant surface gravity is needed. -/
theorem a_common_strictly_increasing_inverse_log_clock_on_a_compact_moving_angular_body_controls_the_same_original_positive_gain_uniformly
    {C:Type*}[TopologicalSpace C][CompactSpace C](P:ℝ→C→C)(a:ℝ→C→ℝ)(w:C→ℝ)
    (E:(ℝ×C)≃ₜ(ℝ×C))(τ:ℝ×C→ℝ)(wc:Continuous w)(pc:∀t,Continuous (P t))
    (pz:∀y,P 0 y=y)(az:∀y,a 0 y=1)(ap:∀s m,0<a s m)
    (forward:∀s m,E (s,m)=(Real.log (a s m)+w m-w (P s m),P s m))
    (back:∀l m,(E.symm (l,m)).1=τ (l,m))
    (bound:∃L>0,∀l v:ℝ,∀m:C,l≤v→0≤τ (v,m)-τ (l,m) ∧ τ (v,m)-τ (l,m)≤L*(v-l)):
    (∀s,Continuous (a s)) ∧ ∀K:ℝ,∃T>0,∀s≥T,∀m:C,K<a s m:=by
  let B:=fun (s:ℝ)(m:C)=>Real.log (a s m)+w m-w (P s m)
  have eq(s:ℝ)(m:C):(E (s,m)).1=B s m:=congrArg Prod.fst (forward s m)
  have τ₀(m:C):τ (0,m)=0:=by
    have hit:E (0,m)=(0,m):=by rw [forward,az,pz,Real.log_one,zero_add,sub_self]
    rw [←back,←hit,E.symm_apply_apply]
  have τs(s:ℝ)(m:C):τ (B s m,P s m)=s:=by
    rw [←back,show (B s m,P s m)=E (s,m) from (forward s m).symm,E.symm_apply_apply]
  constructor
  · intro s
    have c:Continuous (fun m:C=>(E (s,m)).1):=continuous_fst.comp (E.continuous.comp (continuous_const.prodMk continuous_id))
    have fn:a s=(fun m:C=>Real.exp ((E (s,m)).1-w m+w (P s m))):=by
      funext m;rw [eq]
      have e:B s m-w m+w (P s m)=Real.log (a s m):=by dsimp [B];ring
      rw [e,Real.exp_log (ap s m)]
    rw [fn]
    exact Real.continuous_exp.comp ((c.sub wc).add (wc.comp (pc s)))
  · intro K
    obtain ⟨L,Lp,lim⟩:=bound
    obtain ⟨v,cap⟩:=(isCompact_range (continuous_abs.comp wc)).bddAbove
    let W:=|v|
    have wB(m:C):|w m|≤W:=(cap ⟨m,rfl⟩).trans (le_abs_self v)
    let t:=|K|+2*W+2
    have tp:0<t:=by dsimp [t,W];positivity
    refine ⟨L*t,mul_pos Lp tp,?_⟩
    intro s sh m
    have sp:0<s:=(mul_pos Lp tp).trans_le sh
    have Bp:0≤B s m:=by
      by_contra! bad
      have hh:=(lim (B s m) 0 (P s m) bad.le).1
      rw [τ₀,τs] at hh;linarith
    have H':=(lim 0 (B s m) (P s m) Bp).2
    rw [τs,τ₀,sub_zero,sub_zero] at H'
    have lo:t≤B s m:=by
      by_contra! bad
      exact (not_lt_of_ge (sh.trans H')) (mul_lt_mul_of_pos_left bad Lp)
    have w₁:=(abs_le.mp (wB m)).2;have w₂:=(abs_le.mp (wB (P s m))).1
    have log:K<Real.log (a s m):=by dsimp only [t,B] at lo;linarith [le_abs_self K]
    have exp:=Real.add_one_le_exp (Real.log (a s m))
    rw [Real.exp_log (ap s m)] at exp;linarith

private def signedMaterialMove {C:Type*}(P:ℝ→C→C)(a:ℝ→C→ℝ)(s:ℝ)(z:ℝ×ℝ×C):ℝ×ℝ×C:=
  (a s z.2.2*z.1,(a s z.2.2)⁻¹*z.2.1,P s z.2.2)

private theorem physical_signed_move_cancel {C:Type*}(P:ℝ→C→C)(a:ℝ→C→ℝ)
    (pz:∀m,P 0 m=m)(pg:∀s t m,P (s+t) m=P s (P t m))
    (az:∀m,a 0 m=1)(ap:∀s m,0<a s m)(ag:∀s t m,a (s+t) m=a t m*a s (P t m))
    (s:ℝ)(z:ℝ×ℝ×C):signedMaterialMove P a (-s) (signedMaterialMove P a s z)=z:=by
  rcases z with ⟨u,v,m⟩
  have mult:a s m*a (-s) (P s m)=1:=by rw [←ag,neg_add_cancel,az]
  have inv:a (-s) (P s m)=(a s m)⁻¹:=calc
    _ = ((a s m)⁻¹*a s m)*a (-s) (P s m):=by rw [inv_mul_cancel₀ (ap s m).ne',one_mul]
    _ = _:=by rw [mul_assoc,mult,mul_one]
  change (a (-s) (P s m)*(a s m*u),(a (-s) (P s m))⁻¹*((a s m)⁻¹*v),P (-s) (P s m))=(u,v,m)
  rw [inv,←pg,neg_add_cancel,pz,inv_inv,←mul_assoc,inv_mul_cancel₀ (ap s m).ne',one_mul,←mul_assoc,mul_inv_cancel₀ (ap s m).ne',one_mul]

/-- Transport the FULL signed inverse room, not only the positive
punctured quadrant, to any finite point of either affine axis via the
actual stationary diffeomorphism. With a material flight at every point
of the starting room the same is true throughout the translated room.
One direction uses the genuine inverse angular flow. -/
theorem real_reciprocal_stationary_motion_propagates_the_actual_normal_coordinate_inverse_and_open_flight_domain_from_a_uniform_zero_square_to_every_finite_point_of_either_axis
    {C Z:Type*}[TopologicalSpace C][TopologicalSpace Z]
    (P:ℝ→C→C)(a:ℝ→C→ℝ)(Φ:ℝ→Z≃ₜZ)(F:ℝ×ℝ×C→Z)(Fly:(ℝ×ℝ×C)→Prop)
    (pc:∀s,Continuous (P s))(ac:∀s,Continuous (a s))
    (pz:∀m,P 0 m=m)(pg:∀s t m,P (s+t) m=P s (P t m))
    (az:∀m,a 0 m=1)(ap:∀s m,0<a s m)(ag:∀s t m,a (s+t) m=a t m*a s (P t m))
    (escape:∀K:ℝ,∃T>0,∀m,K<a T m)
    (physical:∀s (z:ℝ×ℝ×C),Fly z→Fly (a s z.2.2*z.1,(a s z.2.2)⁻¹*z.2.1,P s z.2.2) ∧
       F (a s z.2.2*z.1,(a s z.2.2)⁻¹*z.2.1,P s z.2.2)=Φ s (F z))
    (δ:ℝ)(dp:0<δ)(start:∀u v m,|u|<δ→|v|<δ→MaterialRoomAt F (u,v,m) ∧ Fly (u,v,m)):
    ∀u v:ℝ,u*v=0→∀m:C,MaterialRoomAt F (u,v,m) ∧ ∀ᶠ z in 𝓝 (u,v,m),Fly z:=by
  classical
  let X:=ℝ×ℝ×C
  let D:=signedMaterialMove P a
  have dc(s:ℝ):Continuous (D s):=by
    let m:=fun z:X=>z.2.2
    have mc:Continuous m:=continuous_snd.comp continuous_snd
    have A:Continuous (fun z:X=>a s z.2.2):=(ac s).comp mc
    exact (A.mul continuous_fst).prodMk (((A.inv₀ (fun z=>(ap s z.2.2).ne')).mul (continuous_fst.comp continuous_snd)).prodMk ((pc s).comp mc))
  let E (s : ℝ) : X ≃ₜ X :=
    { toFun := D s
      invFun := D (-s)
      left_inv := physical_signed_move_cancel P a pz pg az ap ag s
      right_inv := fun z => by
        simpa only [neg_neg] using physical_signed_move_cancel P a pz pg az ap ag (-s) z
      continuous_toFun := dc s
      continuous_invFun := dc (-s) }
  have transport(s:ℝ)(z:X)(room:MaterialRoomAt F z)(germ:∀ᶠ y in 𝓝 z,Fly y):
      MaterialRoomAt F (D s z) ∧ ∀ᶠ y in 𝓝 (D s z),Fly y:=by
    obtain ⟨V,inside,rep⟩:=room
    have inv:(E s).symm (D s z)=z:=(E s).symm_apply_apply z
    have pull:Tendsto (E s).symm (𝓝 (D s z)) (𝓝 z):=by simpa only [inv] using (E s).symm.continuous.tendsto (D s z)
    have back(y:X):D s ((E s).symm y)=y:=(E s).apply_symm_apply y
    have carried:∀ᶠ y in 𝓝 (D s z),Fly y ∧ F y=Φ s (F ((E s).symm y)):=by
      filter_upwards [pull.eventually germ] with y h
      have read:Fly (D s ((E s).symm y)) ∧ F (D s ((E s).symm y))=Φ s (F ((E s).symm y)):=physical s _ h
      rwa [back] at read
    refine ⟨⟨(E s).symm.toOpenPartialHomeomorph.trans (V.trans (Φ s).toOpenPartialHomeomorph),?_,?_⟩,carried.mono (fun _ h=>h.1)⟩
    · refine ⟨mem_univ _,?_,mem_univ _⟩
      change (E s).symm (D s z) ∈ V.source
      rw [inv]
      exact inside
    · filter_upwards [carried,pull.eventually rep] with y h eq
      exact h.2.trans (congrArg (Φ s) eq)
  have near(u v:ℝ)(m:C)(hu:|u|<δ)(hv:|v|<δ):∀ᶠ z:X in 𝓝 (u,v,m),Fly z:=by
    have a₁:Continuous (fun x:X=>|x.1|):=continuous_abs.comp continuous_fst
    have a₂:Continuous (fun x:X=>|x.2.1|):=continuous_abs.comp (continuous_fst.comp continuous_snd)
    filter_upwards [(a₁.tendsto (u,v,m)).eventually (Iio_mem_nhds hu),(a₂.tendsto (u,v,m)).eventually (Iio_mem_nhds hv)] with x hx hy
    exact (start _ _ _ hx hy).2
  have oz:|(0:ℝ)|<δ:=by simpa only [abs_zero] using dp
  intro u v zero m
  rcases mul_eq_zero.mp zero with eq|eq
  · subst u
    obtain ⟨t,_,all⟩:=escape (|v|/δ)
    have aa:=ap t m
    have small:|v/a t m|<δ:=by
      rw [abs_div,abs_of_pos aa]
      apply (div_lt_iff₀ aa).mpr
      rw [mul_comm δ];exact (div_lt_iff₀ dp).mp (all m)
    let z:X:=(0,v/a t m,P t m)
    have mult:a t m*a (-t) (P t m)=1:=by rw [←ag,neg_add_cancel,az]
    have prev:a (-t) (P t m)=(a t m)⁻¹:=calc
      _ = ((a t m)⁻¹*a t m)*a (-t) (P t m):=by rw [inv_mul_cancel₀ aa.ne',one_mul]
      _ = _:=by rw [mul_assoc,mult,mul_one]
    have hit:D (-t) z=(0,v,m):=by
      change (a (-t) (P t m)*0,(a (-t) (P t m))⁻¹*(v/a t m),P (-t) (P t m))=(0,v,m)
      rw [prev,inv_inv,mul_zero,←pg,neg_add_cancel,pz]
      rw [show a t m * (v/a t m) = v by field_simp [aa.ne']]
    exact hit ▸ transport (-t) z (start _ _ _ oz small).1 (near _ _ _ oz small)
  · subst v
    obtain ⟨t,_,all⟩:=escape (|u|/δ)
    let y:=P (-t) m
    have aa:=ap t y
    have small:|u/a t y|<δ:=by
      rw [abs_div,abs_of_pos aa]
      apply (div_lt_iff₀ aa).mpr
      rw [mul_comm δ];exact (div_lt_iff₀ dp).mp (all y)
    let z:X:=(u/a t y,0,y)
    have idy:P t y=m:=by change P t (P (-t) m)=m;rw [←pg,add_neg_cancel,pz]
    have hit:D t z=(u,0,m):=by
      change (a t y*(u/a t y),(a t y)⁻¹*0,P t y)=(u,0,m)
      rw [mul_zero,idy]
      rw [show a t y * (u/a t y) = u by field_simp [aa.ne']]
    exact hit ▸ transport t z (start _ _ _ small oz).1 (near _ _ _ small oz)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_common_strictly_increasing_inverse_log_clock_on_a_compact_moving_angular_body_controls_the_same_original_positive_gain_uniformly
#print axioms EMClassification.C30RSeatEnds.real_reciprocal_stationary_motion_propagates_the_actual_normal_coordinate_inverse_and_open_flight_domain_from_a_uniform_zero_square_to_every_finite_point_of_either_axis
