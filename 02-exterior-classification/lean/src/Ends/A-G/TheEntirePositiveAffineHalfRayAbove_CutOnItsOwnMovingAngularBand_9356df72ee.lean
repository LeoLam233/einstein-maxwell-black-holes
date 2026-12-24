import C30RSeatEndsAffinePeriodDomain
import C30RSeatEndsJointAffine
import C30RSeatEndsFullClock

open Set Filter Function
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section

theorem the_real_cocycle_of_positive_affine_readings_has_identity_value_at_zero
    {C:Type*}(P:ℝ→C→C)(B:ℝ→C→ℝ×ℝ)(pz:∀y,P 0 y=y)
    (speed:∀t y,0<(B t y).2)
    (bg:∀s t y,B (s+t) y=affinePairComposition (B s (P t y)) (B t y)):
    ∀y,B 0 y=(0,1):=by
  intro y
  have z:=bg 0 0 y
  rw [add_zero,pz] at z
  have d:(B 0 y).2=(B 0 y).2*(B 0 y).2:=congrArg Prod.snd z
  have h:(B 0 y).2*((B 0 y).2-1)=0:=by nlinarith only [d]
  have one:(B 0 y).2=1:=by rcases mul_eq_zero.mp h with h|h;exact ((speed 0 y).ne' h).elim;linarith
  have f:(B 0 y).1=(B 0 y).1/(B 0 y).2+(B 0 y).1:=congrArg Prod.fst z
  rw [one, div_one] at f
  exact Prod.ext (by change (B 0 y).1=0;linarith only [f]) one

/-- A continuous field of actual time-cocycles. If a single time returns
all angles and acts on each fibre as a common expanding homothety around
its own (moving) origin, the ENTIRE positive fibre, and only it, occurs
as a translate of the unmodified old cut. No affine completeness at its
unattained vertex and no choice of a time depending continuously on the
angle are assumed. -/
theorem the_continuous_stationary_sweep_of_the_old_mark_is_exactly_the_whole_positive_fibre_of_its_true_fixed_origin_and_every_time_conjugates_these_origins
    {C:Type*}[TopologicalSpace C](P:ℝ→C→C)(B:ℝ→C→ℝ×ℝ)
    (pz:∀y,P 0 y=y)(pg:∀s t y,P (s+t) y=P s (P t y))
    (pc:Continuous (fun w:ℝ×C=>P w.1 w.2))(bc:Continuous (fun w:ℝ×C=>B w.1 w.2))
    (sp:∀s y,0<(B s y).2)(bg:∀s t y,B (s+t) y=affinePairComposition (B s (P t y)) (B t y))
    (T a:ℝ)(gt:1<a)(A:C→ℝ)(ap:∀y,0<A y)
    (fix:∀y,P T y=y)(period:∀y r,readLift (B T y) r+A y=a*(r+A y)):
    (∀t y r,readLift (B t y) r+A (P t y)=(r+A y)/(B t y).2) ∧
    SweptAffineSet (fun t y=>B t (P (-t) y))={w:ℝ×C|0<w.1+A w.2}:=by
  classical
  have bz:=the_real_cocycle_of_positive_affine_readings_has_identity_value_at_zero P B pz sp bg
  have lifts (s t:ℝ)(y:C)(r:ℝ):readLift (B (s+t) y) r=readLift (B s (P t y)) (readLift (B t y) r):=by
    rw [bg]
    change r/((B s (P t y)).2*(B t y).2)+((B t y).1/(B s (P t y)).2+(B s (P t y)).1)
      =(r/(B t y).2+(B t y).1)/(B s (P t y)).2+(B s (P t y)).1
    field_simp [(sp s (P t y)).ne',(sp t y).ne'] <;> ring
  have anchored(y:C):readLift (B T y) (-A y)=-A y:=by
    have h:=period y (-A y)
    rw [neg_add_cancel,mul_zero] at h
    linarith
  have uniqueFixed(y:C)(r:ℝ)(h:readLift (B T y) r=r):r=-A y:=by
    have eq:=period y r
    rw [h] at eq
    have m:(a-1)*(r+A y)=0:=by nlinarith only [eq]
    have :=(mul_eq_zero.mp m).resolve_left (sub_pos.mpr gt).ne'
    linarith
  have origin(s:ℝ)(y:C):readLift (B s y) (-A y)= -A (P s y):=by
    apply uniqueFixed (P s y)
    calc
      _=readLift (B (T+s) y) (-A y):=(lifts T s y (-A y)).symm
      _=readLift (B s (P T y)) (readLift (B T y) (-A y)):=by rw [add_comm T s,lifts]
      _=readLift (B s y) (-A y):=by rw [fix,anchored]
  have changeOrigin(t:ℝ)(y:C)(r:ℝ):readLift (B t y) r+A (P t y)=(r+A y)/(B t y).2:=by
    have o:=origin t y
    change (-A y)/(B t y).2+(B t y).1= -A (P t y) at o
    change r/(B t y).2+(B t y).1+A (P t y)=(r+A y)/(B t y).2
    rw [neg_div] at o
    rw [add_div];linarith only [o]
  refine ⟨changeOrigin,?_⟩
  ext w
  rcases w with ⟨r,y⟩
  let x:=fun s:ℝ=>P (-s) y
  let D:=fun s:ℝ=>(B s (x s)).1
  change (∃t,D t=r) ↔ 0<r+A y
  have pull(s:ℝ):P s (x s)=y:=by change P s (P (-s) y)=y;rw [←pg,add_neg_cancel,pz]
  have shift(s:ℝ):x (T+s)=x s:=by
    have e:P (-T) y=y:=by calc
      _=P (-T) (P T y):=by rw [fix]
      _=y:=by rw [←pg,neg_add_cancel,pz]
    change P (-(T+s)) y=P (-s) y
    rw [show -(T+s)= -s+ -T by ring,pg,e]
  have times(s:ℝ):D (T+s)=readLift (B T y) (D s):=by
    change (B (T+s) (x (T+s))).1=readLift (B T y) (B s (x s)).1
    rw [shift,bg,pull];rfl
  constructor
  · rintro ⟨s,rfl⟩
    have v:=changeOrigin s (x s) 0
    rw [pull,zero_add] at v
    change 0/(B s (x s)).2+(B s (x s)).1+A y=A (x s)/(B s (x s)).2 at v
    rw [zero_div,zero_add] at v
    change 0<(B s (x s)).1+A y
    rw [v]; exact div_pos (ap (x s)) (sp s _)
  · intro h
    have dc:Continuous D:=(bc.comp (continuous_id.prodMk (pc.comp (continuous_neg.prodMk continuous_const)))).fst
    have z:(0:ℝ)∈Set.range D:=by
      refine ⟨0,?_⟩
      change (B 0 (P (-0) y)).1=0
      rw [bz]
    have bij:BijOn (readLift (B T y)) (range D) (range D):=by
      refine ⟨?_,?_,?_⟩
      · rintro _ ⟨s,rfl⟩;exact ⟨T+s,times s⟩
      · intro u _ v _ eq
        change u/(B T y).2+(B T y).1=v/(B T y).2+(B T y).1 at eq
        have h:=add_right_cancel eq
        field_simp [(sp T y).ne'] at h
        exact h
      · rintro _ ⟨s,rfl⟩
        exact ⟨D (s-T),⟨s-T,rfl⟩,by rw [←times,show T+(s-T)=s by ring]⟩
    have drift:0<(B T y).1:=by
      have h0:=period y 0
      change 0/(B T y).2+(B T y).1+A y=a*(0+A y) at h0
      simp only [zero_div,zero_add] at h0
      nlinarith only [h0,mul_pos (sub_pos.mpr gt) (ap y)]
    have reach:=(invariant_actual_affine_interval_contains_the_entire_advancing_component_including_the_whole_line_in_the_translation_case
        (range D) (fun _ hu _ hv _ l u=>(isPreconnected_range dc).Icc_subset hu hv ⟨l,u⟩) z (B T y) (sp T y) drift bij).1
    apply reach
    nlinarith only [period y r,mul_pos (sub_pos.mpr gt) h]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_continuous_stationary_sweep_of_the_old_mark_is_exactly_the_whole_positive_fibre_of_its_true_fixed_origin_and_every_time_conjugates_these_origins
