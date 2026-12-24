import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
open Set Filter Function MeasureTheory
open scoped Topology Interval
noncomputable section
namespace EMClassification.C30RSeatEnds

def nativeWeightedAffineClock {X:Type*}(K:ℝ→X→ℝ)(p κ:ℝ)(u:ℝ)(y:X):ℝ:=
  (∫t in (0:ℝ)..p,Real.exp (-κ*t)*K (u+t) y)/(∫t in (0:ℝ)..p,Real.exp (-κ*t))

/-- Average the actual affine coordinate in the time window, not the spacetime points.
Both affine covariance and the true parameter range survive. No division by gravity occurs. -/
theorem the_weighted_mean_of_the_same_affine_time_has_exact_constant_nonaffinity_on_the_whole_original_generator_and_commutes_with_its_actual_stationary_affine_transport
 {X:Type*}(K:ℝ→X→ℝ)(P:ℝ→X→X)(off mul:ℝ→X→ℝ)(p κ:ℝ)(hp:0<p)
 (kc:∀y,Continuous (fun u=>K u y))(inc:∀y,StrictMono (fun u=>K u y))
 (mov:∀s u y,K (u+s) (P s y)=off s y+mul s y*K u y)
 (idp:∀y,P p y=y)(gain:∀y,mul p y=Real.exp (κ*p)):
 let θ:=nativeWeightedAffineClock K p κ
 (∀s u y,θ (u+s) (P s y)=off s y+mul s y*θ u y) ∧
 (∀u y,K u y<θ u y ∧ θ u y<K (u+p) y) ∧
 (∀y,StrictMono (fun u=>θ u y) ∧ range (fun u=>θ u y)=range (fun u=>K u y)) ∧
 ∀u y,∃a>0,HasDerivAt (fun t=>θ t y) a u ∧ HasDerivAt (deriv (fun t=>θ t y)) (κ*a) u:=by
 classical
 intro θ
 let w:ℝ→ℝ:=fun t=>Real.exp (-κ*t)
 have wp(t:ℝ):0<w t:=Real.exp_pos _
 have wc:Continuous w:=Real.continuous_exp.comp (continuous_const.mul continuous_id)
 let N:=∫t in (0:ℝ)..p,w t
 have np:0<N:=intervalIntegral.integral_pos hp wc.continuousOn (fun t _=>(wp t).le) ⟨0,⟨le_rfl,hp.le⟩,wp _⟩
 let F:ℝ→X→ℝ→ℝ:=fun u y t=>w t*K (u+t) y
 have fc(u:ℝ)(y:X):Continuous (F u y):=wc.mul ((kc y).comp (continuous_const.add continuous_id))
 have value(u:ℝ)(y:X):θ u y=(∫t in (0:ℝ)..p,F u y t)/N:=rfl
 have cov(s u:ℝ)(y:X):θ (u+s) (P s y)=off s y+mul s y*θ u y:=by
  rw [value,value]
  have eq:(∫t in (0:ℝ)..p,F (u+s) (P s y) t)=∫t in (0:ℝ)..p,off s y*w t+mul s y*F u y t:=by
   apply intervalIntegral.integral_congr
   intro t ht
   dsimp only [F];rw [show (u+s)+t=(u+t)+s by ring,mov];ring
  have c1:Continuous (fun t=>off s y*w t):=continuous_const.mul wc
  have c2:Continuous (fun t=>mul s y*F u y t):=continuous_const.mul (fc u y)
  rw [eq,intervalIntegral.integral_add (c1.intervalIntegrable 0 p) (c2.intervalIntegrable 0 p),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change (off s y*N+mul s y*_)/N=_
  field_simp [np.ne']
 have strict(y:X):StrictMono (fun u=>θ u y):=by
  intro a b ab
  change θ a y<θ b y
  rw [value,value]
  apply (div_lt_div_iff_of_pos_right np).mpr
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hp (fc a y).continuousOn (fc b y).continuousOn
  · intro x hx;exact (mul_lt_mul_of_pos_left (inc y (by linarith : a+x<b+x)) (wp x)).le
  · exact ⟨0,⟨le_rfl,hp.le⟩,mul_lt_mul_of_pos_left (inc y (by linarith : a+0<b+0)) (wp 0)⟩
 have bounds(u:ℝ)(y:X):K u y<θ u y ∧ θ u y<K (u+p) y:=by
  have lo:Continuous (fun t=>w t*K u y):=wc.mul continuous_const
  have hi:Continuous (fun t=>w t*K (u+p) y):=wc.mul continuous_const
  rw [value,lt_div_iff₀ np,div_lt_iff₀ np,mul_comm (K u y) N,mul_comm (K (u+p) y) N]
  change (∫t in (0:ℝ)..p,w t)*K u y<_ ∧ _<(∫t in (0:ℝ)..p,w t)*K (u+p) y
  rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_mul_const]
  constructor
  · apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hp lo.continuousOn (fc u y).continuousOn
    · intro t ht;exact mul_le_mul_of_nonneg_left ((inc y).monotone (by linarith [ht.1])) (wp t).le
    · exact ⟨p,⟨hp.le,le_rfl⟩,mul_lt_mul_of_pos_left (inc y (by linarith : u<u+p)) (wp p)⟩
  · apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hp (fc u y).continuousOn hi.continuousOn
    · intro t ht;exact mul_le_mul_of_nonneg_left ((inc y).monotone (by linarith [ht.2])) (wp t).le
    · exact ⟨0,⟨le_rfl,hp.le⟩,mul_lt_mul_of_pos_left (inc y (by linarith : u+0<u+p)) (wp 0)⟩
 have rate(y:X):
    let h:=fun u=>θ u y
    let c:=w p*off p y/N
    ∀u,HasDerivAt h (κ*h u+c) u:=by
  intro h c
  let g:ℝ→ℝ:=fun u=>w u*K u y
  let B:ℝ→ℝ:=fun u=>∫t in (0:ℝ)..u,g t
  have gc:Continuous g:=wc.mul (kc y)
  have bd(u:ℝ):HasDerivAt B (g u) u:=intervalIntegral.integral_hasDerivAt_right (gc.intervalIntegrable ..) gc.stronglyMeasurable.stronglyMeasurableAtFilter gc.continuousAt
  let A:ℝ→ℝ:=fun u=>B (u+p)-B u
  have ad(u:ℝ):HasDerivAt A (g (u+p)-g u) u:=by
    have raw:HasDerivAt (B ∘ fun x:ℝ=>x+p) (g (u+p)*1) u:=
      (bd (u+p)).comp u ((hasDerivAt_id' u).add_const p)
    have t:HasDerivAt (fun z:ℝ=>B (z+p)) (g (u+p)) u:=raw.congr_deriv (mul_one _)
    exact t.sub (bd u)
  have ea(u t:ℝ):w t=Real.exp (κ*u)*w (t+u):=by
    dsimp [w];rw [←Real.exp_add];congr 1;ring
  have expr(t:ℝ):h t=Real.exp (κ*t)*A t/N:=by
    rw [show h t=θ t y from rfl,value]
    have lin:(∫s in (0:ℝ)..p,F t y s)=Real.exp (κ*t)*(∫s in (0:ℝ)..p,g (s+t)):=by
      rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr
      intro v hv;change w v*K (t+v) y=Real.exp (κ*t)*(w (v+t)*K (v+t) y)
      rw [ea t v,add_comm t v,mul_assoc]
    have adj : (∫v in (0:ℝ)..t, g v) + (∫v in t..(t+p),g v) = ∫v in (0:ℝ)..(t+p),g v :=
       intervalIntegral.integral_add_adjacent_intervals (gc.intervalIntegrable (0:ℝ) t) (gc.intervalIntegrable t (t+p))
    have rng:(∫s in t..t+p,g s)=A t:=by dsimp [A,B];linarith
    rw [lin,intervalIntegral.integral_comp_add_right,zero_add,add_comm p t,rng]
  have fe:h=(fun t:ℝ=>Real.exp (κ*t)*A t/N):=funext expr
  intro u
  have ed:HasDerivAt (fun t:ℝ=>Real.exp (κ*t)) (Real.exp (κ*u)*κ) u:=by
    simpa only [mul_one] using (((hasDerivAt_id' u).const_mul κ).exp)
  have diff:g (u+p)-g u=w u*w p*off p y:=by
    have ky:=mov p u y
    rw [idp,gain] at ky
    change w (u+p)*K (u+p) y-w u*K u y=_
    have ww:w (u+p)=w u*w p:=by dsimp only [w];rw [←Real.exp_add];congr 1;ring
    rw [ww,ky];dsimp only [w];rw [neg_mul,Real.exp_neg,neg_mul,Real.exp_neg];field_simp <;> ring
  rw [fe]
  apply ((ed.mul (ad u)).div_const N).congr_deriv
  rw [diff];dsimp only [w,c];rw [neg_mul,Real.exp_neg,neg_mul,Real.exp_neg];field_simp <;> ring
 have regular(y:X):
    let h:=fun u=>θ u y
    ∀u,∃a>0,HasDerivAt h a u ∧ HasDerivAt (deriv h) (κ*a) u:=by
  intro h
  let a:ℝ→ℝ:=fun u=>κ*h u+w p*off p y/N
  have hd(u:ℝ):HasDerivAt h (a u) u:=rate y u
  have da(u:ℝ):HasDerivAt a (κ*a u) u:=((hd u).const_mul κ).add_const _
  have he:deriv h=a:=funext fun u=>(hd u).deriv
  let z:ℝ→ℝ:=fun u=>w u*a u
  have dz(u:ℝ):HasDerivAt z 0 u:=by
    have ew:HasDerivAt w (w u*(-κ)) u:=by
      simpa only [mul_one] using (((hasDerivAt_id' u).const_mul (-κ)).exp)
    apply (ew.mul (da u)).congr_deriv
    ring
  intro u
  have nn:0≤a u:=(hd u).nonneg_of_monotone (strict y).monotone
  have pos:0<a u:=by
    by_contra! bad
    have az:a u=0:=le_antisymm bad nn
    have allzero(t:ℝ):deriv h t=0:=by
      have eq:=is_const_of_deriv_eq_zero (fun r=>(dz r).differentiableAt) (fun r=>(dz r).deriv) t u
      change w t*a t=w u*a u at eq
      rw [az,mul_zero] at eq
      rw [he];exact (mul_eq_zero.mp eq).resolve_left (wp t).ne'
    exact (strict y zero_lt_one).ne (is_const_of_deriv_eq_zero (fun t=>(hd t).differentiableAt) allzero 0 1)
  exact ⟨a u,pos,hd u,by rw [he];exact da u⟩
 refine ⟨cov,bounds,?_,fun u y=>regular y u⟩
 intro y
 refine ⟨strict y,Set.Subset.antisymm ?_ ?_⟩
 · rintro x ⟨u,rfl⟩
   obtain ⟨v,_,eq⟩:=intermediate_value_Icc (show u≤u+p by linarith) (kc y).continuousOn ⟨(bounds u y).1.le,(bounds u y).2.le⟩
   exact ⟨v,eq⟩
 · rintro x ⟨u,rfl⟩
   have tc:Continuous (fun t=>θ t y):=continuous_iff_continuousAt.mpr (fun t=>(rate y t).continuousAt)
   have lo:= (bounds (u-p) y).2
   rw [sub_add_cancel] at lo
   obtain ⟨v,_,eq⟩:=intermediate_value_Icc (show u-p≤u by linarith) tc.continuousOn ⟨lo.le,(bounds u y).1.le⟩
   exact ⟨v,eq⟩
end EMClassification.C30RSeatEnds
end
#print axioms EMClassification.C30RSeatEnds.the_weighted_mean_of_the_same_affine_time_has_exact_constant_nonaffinity_on_the_whole_original_generator_and_commutes_with_its_actual_stationary_affine_transport
