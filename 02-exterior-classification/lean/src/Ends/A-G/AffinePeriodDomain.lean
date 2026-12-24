import C30RSeatEndsAffineLift
open Set Function Topology
namespace EMClassification.C30RSeatEnds
noncomputable section

private theorem increasing_period_crosses_between_any_two_strictly_advancing_affine_points
    (f:ℝ→ℝ)(m d:ℝ)(form:∀r,f r=m*r+d)(mono:Monotone f)(x y:ℝ)(xy:x≤y)(hx:x<f x)(hy:y<f y):
    ∃n:ℕ,y≤f^[n] x:=by
  by_contra! never
  let ε:=min (f x-x) (f y-y)
  have eps:0<ε:=lt_min (sub_pos.mpr hx) (sub_pos.mpr hy)
  have away(z:ℝ)(xz:x≤z)(zy:z≤y):ε≤f z-z:=by
    rcases le_total 1 m with hm|hm
    · apply (min_le_left _ _).trans
      rw [form,form];nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr xz)]
    · apply (min_le_right _ _).trans
      rw [form,form];nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr zy)]
  have lower(n:ℕ):x+(n:ℝ)*ε≤f^[n] x:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have xz:x≤f^[n] x:=le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) eps.le)) ih
      have z:=away _ xz (never n).le
      rw [Nat.cast_succ,Function.iterate_succ_apply'];linarith
  obtain ⟨n,nh⟩:=exists_nat_gt ((y-x)/ε)
  have hn: y-x<(n:ℝ)*ε:=(div_lt_iff₀ eps).mp nh
  linarith [lower n,never n]

/-- The expanding and the unit-gain cases do NOT require completeness of the
ambient extension. Bijectivity on the *actual* maximal ray plus strict advance
forces the entire advancing component of the affine line to be attained. -/
theorem invariant_actual_affine_interval_contains_the_entire_advancing_component_including_the_whole_line_in_the_translation_case
    (I:Set ℝ)(conv:∀x∈I,∀y∈I,∀r:ℝ,x≤r→ r≤y→ r∈I)(zero:(0:ℝ)∈I)
    (b:ℝ×ℝ)(speed:0<b.2)(drift:0<b.1)(bij:BijOn (readLift b) I I):
    let f:=readLift b
    (∀r:ℝ,r<f r→ r∈I) ∧ (b.2=1→I=univ) ∧
      (b.2<1→Ioi (b.1/(1-b.2⁻¹))⊆I) ∧
      (1<b.2→Iio (b.1/(1-b.2⁻¹))⊆I) :=by
  intro f
  have form(r:ℝ):f r=b.2⁻¹*r+b.1:=by change r/b.2+b.1=_;rw [div_eq_inv_mul]
  have inc:StrictMono f:=by
    intro x y xy
    change x/b.2+b.1<y/b.2+b.1
    linarith only [div_lt_div_of_pos_right xy speed]
  have self(r:ℝ):f r∈I↔r∈I:=by
    constructor
    · intro fr;obtain ⟨s,si,e⟩:=bij.surjOn fr;exact inc.injective e ▸ si
    · exact fun h=>bij.mapsTo h
  have iter(n:ℕ)(r:ℝ):f^[n] r∈I↔r∈I:=by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [Function.iterate_succ_apply'];exact (self _).trans ih
  have zpos:0<f 0:=by simpa only [form,zero_add,mul_zero] using drift
  have full(r:ℝ)(h:r<f r):r∈I:=by
    rcases le_total 0 r with hr|hr
    · obtain ⟨n,nr⟩:=increasing_period_crosses_between_any_two_strictly_advancing_affine_points f _ _ form inc.monotone 0 r hr zpos h
      exact conv 0 zero (f^[n] 0) ((iter n 0).mpr zero) r hr nr
    · obtain ⟨n,nr⟩:=increasing_period_crosses_between_any_two_strictly_advancing_affine_points f _ _ form inc.monotone r 0 hr h zpos
      apply (iter n r).mp
      exact conv 0 zero (f^[n] 0) ((iter n 0).mpr zero) (f^[n] r) nr ((inc.monotone.iterate n) hr)
  refine ⟨full,?_,?_,?_⟩
  · intro eq;apply eq_univ_of_forall;intro r;apply full
    rw [form,eq,inv_one,one_mul];linarith
  · intro lt r Above;apply full
    have m:1<b.2⁻¹:=one_lt_inv₀ speed |>.mpr lt
    have ar: b.1>r*(1-b.2⁻¹):=(div_lt_iff_of_neg (sub_neg.mpr m)).mp Above
    rw [form];linarith
  · intro gt r Below;apply full
    have m:b.2⁻¹<1:=inv_lt_one_of_one_lt₀ gt
    have ar:r*(1-b.2⁻¹)<b.1:=(lt_div_iff₀ (sub_pos.mpr m)).mp Below
    rw [form];linarith
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.invariant_actual_affine_interval_contains_the_entire_advancing_component_including_the_whole_line_in_the_translation_case
