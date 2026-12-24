import C30RSeatEndsActualClockExponentialRoom
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Filter Function Metric Topology
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

private theorem decreasing_half_room (f:ℝ×E→ℝ)(y:E)(smooth:ContDiffAt ℝ ∞ f (0,y))
    (near:∀ᶠ a in 𝓝 ((0:ℝ),y),DifferentiableAt ℝ f a)(zero:∀ᶠ x in 𝓝 y,f (0,x)=0)
    (strict:fderiv ℝ f (0,y) (1,0)<0):
    ∀ᶠ a:ℝ×E in 𝓝 (0,y),f a<0 ↔ 0<a.1:=by
  have c:ContinuousAt (fun a:ℝ×E=>fderiv ℝ f a (1,0)) (0,y):=
    ((smooth.fderiv_right (m:=0) (by simp)).clm_apply contDiffAt_const).continuousAt
  have n:=near.and (c.eventually (Iio_mem_nhds strict))
  obtain ⟨R,Rp,box⟩:=Metric.mem_nhds_iff.mp n
  obtain ⟨K,Kp,cut⟩:=Metric.mem_nhds_iff.mp zero
  let r:=min R K
  have rp:0<r:=lt_min Rp Kp
  filter_upwards [ball_mem_nhds ((0:ℝ),y) rp] with a ha
  have price:max (dist a.1 0) (dist a.2 y)<r:=ha
  have x:dist a.2 y<r:=(max_lt_iff.mp price).2
  have z:f (0,a.2)=0:=cut (x.trans_le (min_le_right _ _))
  let J:=Ioo (-r) r
  have fit(t:ℝ)(ht:t∈J):DifferentiableAt ℝ f (t,a.2) ∧ fderiv ℝ f (t,a.2) (1,0)<0:=by
    apply box
    change max (dist t 0) (dist a.2 y)<R
    exact lt_of_lt_of_le (max_lt_iff.mpr ⟨by simpa only [Real.dist_eq,sub_zero,abs_lt,J,mem_Ioo] using ht,x⟩) (min_le_left _ _)
  have deriv₁(t:ℝ)(ht:t∈J):HasDerivAt (fun s:ℝ=>f (s,a.2)) (fderiv ℝ f (t,a.2) (1,0)) t:=
    (fit t ht).1.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a.2))
  have m:StrictAntiOn (fun t=>f (t,a.2)) J:=by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro t ht;exact (deriv₁ t ht).continuousAt.continuousWithinAt
    · intro t ht;have h:=interior_subset ht;rw [(deriv₁ t h).deriv];exact (fit t h).2
  have inz:(0:ℝ)∈J:=⟨neg_lt_zero.mpr rp,rp⟩
  have ins:a.1∈J:=by simpa only [Real.dist_eq,sub_zero,abs_lt,J,mem_Ioo] using (max_lt_iff.mp price).1
  constructor
  · intro h
    by_contra! h'
    have v:=m.antitoneOn ins inz h'
    change f (0,a.2)≤f a at v
    rw [z] at v;exact (not_lt_of_ge v) h
  · intro h
    have v:=m inz ins h
    change f a < f (0,a.2) at v
    rwa [z] at v

/-- A genuine defining function pulled back by the original spacetime
tube has a nonzero differential; the whole zero radial slice belongs to
the native horizon. One physical inward null ray then fixes the sign
throughout an open product, not only along that one ray. -/
theorem a_regular_native_horizon_containing_the_whole_true_zero_slice_has_one_uniformly_selected_positive_open_half_room_from_one_entering_true_radial_ray
    (f:ℝ×E→ℝ)(y:E)(smooth:ContDiffAt ℝ ∞ f (0,y))
    (near:∀ᶠ a in 𝓝 ((0:ℝ),y),DifferentiableAt ℝ f a)(zero:∀ᶠ x in 𝓝 y,f (0,x)=0)
    (regular:fderiv ℝ f (0,y)≠0)(entered:∀ᶠ r in 𝓝[>] (0:ℝ),f (r,y)<0):
    fderiv ℝ f (0,y) (1,0)<0 ∧ ∀ᶠ a:ℝ×E in 𝓝 (0,y),f a<0 ↔ 0<a.1:=by
  let L:=fderiv ℝ f (0,y)
  have slice(v:E):L (0,v)=0:=by
    let e:E→ℝ×E:=fun a=>(0,a)
    have de:HasFDerivAt e ((0:E→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ E)) y:=
      (hasFDerivAt_const (0:ℝ) y).prodMk (hasFDerivAt_id y)
    have df:=(smooth.differentiableAt (by simp)).hasFDerivAt.comp y de
    have z:(f∘e)=ᶠ[𝓝 y](fun _:E=>(0:ℝ)):=zero
    have D: fderiv ℝ (f∘e) y=0:=by exact z.fderiv_eq.trans (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv
    have vv:=DFunLike.congr_fun (df.fderiv.symm.trans D) v
    exact vv
  have non:L (1,0)≠0:=by
    intro eq
    apply regular
    apply ContinuousLinearMap.ext
    rintro ⟨r,v⟩
    have dec:((r,v):ℝ×E)=r • (1,0)+(0,v):=by ext <;> simp
    change L (r,v)=0
    rw [dec,map_add,map_smul,eq,slice,smul_zero,add_zero]
  have neg:L (1,0)<0:=by
    rcases lt_or_gt_of_ne non with a|b
    · exact a
    · let g:=fun a:ℝ×E=> -f a
      have sg:ContDiffAt ℝ ∞ g (0,y):=smooth.neg
      have ng:∀ᶠ a in 𝓝 ((0:ℝ),y),DifferentiableAt ℝ g a:=near.mono (fun _ h=>h.neg)
      have zg:∀ᶠ x in 𝓝 y,g (0,x)=0:=zero.mono (fun _ h=>by simp only [g,h,neg_zero])
      have dg:fderiv ℝ g (0,y) (1,0)<0:=by
        change (fderiv ℝ (-f) (0,y)) (1,0)<0
        rw [(smooth.differentiableAt (by simp)).hasFDerivAt.neg.fderiv]
        exact neg_neg_of_pos b
      have side:=decreasing_half_room g y sg ng zg dg
      have j:Tendsto (fun r:ℝ=>(r,y)) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ),y)):=
        (continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt
      obtain ⟨r,hs,he,hr⟩:=((j.eventually side).and (entered.and self_mem_nhdsWithin)).exists
      have gs:g (r,y)<0:=hs.mpr hr
      exact False.elim ((not_lt_of_ge (neg_nonneg.mpr he.le)) gs)
  exact ⟨neg,decreasing_half_room f y smooth near zero neg⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_regular_native_horizon_containing_the_whole_true_zero_slice_has_one_uniformly_selected_positive_open_half_room_from_one_entering_true_radial_ray
