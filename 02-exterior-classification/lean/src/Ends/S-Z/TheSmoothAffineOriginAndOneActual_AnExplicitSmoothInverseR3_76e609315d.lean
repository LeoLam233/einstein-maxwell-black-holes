import C30RSeatEndsTheEntirePositiveAffineHalfRayAboveItsActualFixedPointIsReachedByTrueStationaryTranslatesOfTheUnchangedOrdinaryCutOnItsOwnMovingAngularBand
import C30RSeatEndsOneMeanOverTheActualAngularReturnStraightensTheGenuineMovingNormalScaleForEveryStationaryTimeWithoutASelectedAngularOrigin

open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
variable {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]

/-- Native angular gauge, positive reached interval, and its genuine
all-time stationary product clock. The zero of the logarithmic time is
different from the original marked section; the last column explicitly
recovers this latter section in the same coordinates. -/
def ActuallyNormalizedPositiveAffineClock (P:ℝ→X→X)(B:ℝ→X→ℝ×ℝ)(A w:X→ℝ)(κ:ℝ):Prop:=
  let I:=𝓘(ℝ,ℝ×ℝ);let Z:=RModel.prod I
  let Ω:=SweptAffineSet (fun s y=>B s (P (-s) y))
  let K:=fun v:ℝ×X=>Real.exp (κ*v.1-w v.2)-A v.2
  let U:=fun v:ℝ×X=>(Real.log (v.1+A v.2)+w v.2)/κ
  ContMDiff I RModel ∞ w ∧ Ω={v:ℝ×X|0<v.1+A v.2} ∧ IsOpen Ω ∧
   ContMDiff Z RModel ∞ K ∧ (∀v∈Ω,ContMDiffAt Z RModel ∞ U v) ∧
   (∀v:ℝ×X,(K v,v.2)∈Ω ∧ U (K v,v.2)=v.1) ∧
   (∀v∈Ω,K (U v,v.2)=v.1) ∧
   (∀t y,HasDerivAt (fun u:ℝ=>K (u,y)) (κ*Real.exp (κ*t-w y)) t ∧ 0<κ*Real.exp (κ*t-w y)) ∧
   (∀s t y,K (t+s,P s y)=readLift (B s y) (K (t,y))) ∧
   (∀y,K ((Real.log (A y)+w y)/κ,y)=0)

theorem the_actual_positive_affine_normal_cocycle_has_an_explicit_smooth_stationary_time_and_reciprocal_radius_on_its_whole_genuinely_reached_half_for_every_real_time
    (P:ℝ→X→X)(B:ℝ→X→ℝ×ℝ)(pz:∀y,P 0 y=y)(pg:∀s t y,P (s+t) y=P s (P t y))
    (pc:Continuous (fun z:ℝ×X=>P z.1 z.2))
    (bs:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) (RModel.prod RModel) ∞ (fun z:ℝ×X=>B z.1 z.2))
    (sp:∀s y,0<(B s y).2)(bg:∀s t y,B (s+t) y=affinePairComposition (B s (P t y)) (B t y))
    (T a:ℝ)(tp:0<T)(gt:1<a)(A:X→ℝ)(as':ContMDiff 𝓘(ℝ,ℝ×ℝ) RModel ∞ A)(ap:∀y,0<A y)
    (fix:∀y,P T y=y)(slope:∀y,(B T y).2=a⁻¹)(period:∀y r,readLift (B T y) r+A y=a*(r+A y)):
    ∃w:X→ℝ,ActuallyNormalizedPositiveAffineClock P B A w (Real.log a/T):=by
  classical
  let I:=𝓘(ℝ,ℝ×ℝ);let Z:=RModel.prod I;let κ:=Real.log a/T
  let b:=fun (s:ℝ)(y:X)=> -Real.log (B s y).2
  have kp:0<κ:=div_pos (Real.log_pos gt) tp
  have lift(s:ℝ)(y:X):Real.exp (b s y)=(B s y).2⁻¹:=by
    change Real.exp (-Real.log (B s y).2)=_
    rw [Real.exp_neg,Real.exp_log (sp s y)]
  have breg:ContMDiff Z RModel ∞ (fun z:ℝ×X=>b z.1 z.2):=by
    intro z
    change ContMDiffAt Z RModel ∞ (fun u:ℝ×X=>-Real.log (B u.1 u.2).2) z
    exact ((contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr (sp _ _).ne')).comp z (bs.snd z)).neg
  have bh(s t:ℝ)(x:X):b (s+t) x=b s x+b t (P s x):=by
    change -Real.log (B (s+t) x).2=_;rw [add_comm s t,bg]
    change -Real.log ((B t (P s x)).2*(B s x).2)= -Real.log (B s x).2+ -Real.log (B t (P s x)).2
    rw [Real.log_mul (sp _ _).ne' (sp _ _).ne'];ring
  have price(x:X):b T x=κ*T:=by
    change -Real.log (B T x).2=(Real.log a/T)*T;rw [slope,Real.log_inv,neg_neg,div_mul_cancel₀ _ tp.ne']
  let w:=fun x:X=>(∫t in (0:ℝ)..T,b t x)/T
  obtain ⟨ws,eq⟩:=one_actual_finite_period_whose_normal_gain_is_constant_on_the_true_angular_band_gives_a_smooth_gauge_in_which_every_real_time_has_that_exact_constant_rate P b breg bh T tp κ price
  change ContMDiff I RModel ∞ w at ws
  change ∀s x,b s x+w (P s x)-w x=κ*s at eq
  obtain ⟨line,Ωeq⟩:=the_continuous_stationary_sweep_of_the_old_mark_is_exactly_the_whole_positive_fibre_of_its_true_fixed_origin_and_every_time_conjugates_these_origins P B pz pg pc bs.continuous sp bg T a gt A ap fix period
  let Ω:=SweptAffineSet (fun s y=>B s (P (-s) y))
  let K:=fun v:ℝ×X=>Real.exp (κ*v.1-w v.2)-A v.2
  let U:=fun v:ℝ×X=>(Real.log (v.1+A v.2)+w v.2)/κ
  have hΩ(v:ℝ×X):v∈Ω ↔ 0<v.1+A v.2:=by change v∈SweptAffineSet _ ↔ _;rw [Ωeq];rfl
  have openΩ:IsOpen Ω:=by
    change IsOpen (SweptAffineSet _)
    rw [Ωeq]
    exact isOpen_lt continuous_const (continuous_fst.add (as'.continuous.comp continuous_snd))
  have sR:ContMDiff Z RModel ∞ (fun z:ℝ×X=>z.1+A z.2):=contMDiff_fst.add (as'.comp contMDiff_snd)
  have ex:ContMDiff RModel RModel ∞ Real.exp:=contMDiff_iff_contDiff.mpr Real.contDiff_exp
  have ks:ContMDiff Z RModel ∞ K:=(ex.comp ((contMDiff_const.mul contMDiff_fst).sub (ws.comp contMDiff_snd))).sub (as'.comp contMDiff_snd)
  have us(v:ℝ×X)(hv:v∈Ω):ContMDiffAt Z RModel ∞ U v:=by
    have sl : ContMDiffAt RModel RModel ∞ Real.log (v.1+A v.2) :=
      contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr ((hΩ v).mp hv).ne')
    exact ((sl.comp v (sR v)).add ((ws.comp contMDiff_snd) v)).div₀ contMDiffAt_const kp.ne'
  have point(v:ℝ×X):K v+A v.2=Real.exp (κ*v.1-w v.2):=by dsimp [K];ring
  have zK(v:ℝ×X):(K v,v.2)∈Ω ∧ U (K v,v.2)=v.1:=by
    refine ⟨(hΩ _).mpr (by change 0<K v+A v.2;rw [point];exact Real.exp_pos _),?_⟩
    change (Real.log (K v+A v.2)+w v.2)/κ=v.1
    rw [point,Real.log_exp];field_simp [kp.ne'];ring
  have bk(v:ℝ×X)(hv:v∈Ω):K (U v,v.2)=v.1:=by
    change Real.exp (κ*((Real.log (v.1+A v.2)+w v.2)/κ)-w v.2)-A v.2=v.1
    rw [show κ*((Real.log (v.1+A v.2)+w v.2)/κ)-w v.2=Real.log (v.1+A v.2) by field_simp [kp.ne'] <;>ring,
      Real.exp_log ((hΩ v).mp hv)];ring
  refine ⟨w,ws,Ωeq,openΩ,ks,us,zK,bk,?_,?_,?_⟩
  · intro t y
    have dv:HasDerivAt (fun u:ℝ=>κ*u-w y) κ t:=by simpa using ((hasDerivAt_id t).const_mul κ).sub_const (w y)
    have dr:=dv.exp.sub_const (A y)
    exact ⟨by
      change HasDerivAt (fun u:ℝ=>Real.exp (κ*u-w y)-A y) (κ*Real.exp (κ*t-w y)) t
      convert dr using 1 <;> ring,mul_pos kp (Real.exp_pos _)⟩
  · intro s t y
    have converted:Real.exp (κ*(t+s)-w (P s y))=Real.exp (κ*t-w y)/(B s y).2:=by
      rw [div_eq_mul_inv,←lift,←Real.exp_add]
      congr 1
      nlinarith only [eq s y]
    have ar:=line s y (K (t,y))
    rw [point,←converted] at ar
    change Real.exp (κ*(t+s)-w (P s y))-A (P s y)=_
    linarith
  · intro y
    have v:(0,y)∈Ω:=(hΩ _).mpr (by change 0<0+A y;simpa using ap y)
    simpa only [U,zero_add] using bk (0,y) v
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_positive_affine_normal_cocycle_has_an_explicit_smooth_stationary_time_and_reciprocal_radius_on_its_whole_genuinely_reached_half_for_every_real_time
