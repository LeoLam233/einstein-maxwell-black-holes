import TOD4_DEGENERATE_END_ACTUAL_NH_NORMALIZED_PULLBACK_R3

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
noncomputable section
set_option autoImplicit false

variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
local notation "Z" => actualNHSpacetimePhase E

/-- The  scaled columns first subtract the drift from the true old
angular lane. They then read the same density radius r=Γ x.
The signed material orientation is carried only by the time leg. -/
def c30rTod5ActualDensityClockGaussianFrame (Γ x σ:ℝ)(D:E→L[ℝ]ℝ)(W:E):Z→L[ℝ]Z :=
  let C:=σ • ContinuousLinearMap.fst ℝ ℝ (ℝ×E) +
    (ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×E))
  let R:Z→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×E))
  let Y:Z→L[ℝ]E:=(ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×E)) -
    C.smulRight W
  ((1/x) • C).prod ((((Γ*x) • R)+x • (D.comp Y)).prod Y)

theorem c30rTod5_the_actual_scaled_density_frame_reads_its_true_three_gaussian_columns
    (Γ x σ:ℝ)(D:E→L[ℝ]ℝ)(W:E)(u:Z) :
    let θ:=u.2.2-(σ*u.1+u.2.1) • W
    c30rTod5ActualDensityClockGaussianFrame Γ x σ D W u =
      ((σ*u.1+u.2.1)/x,Γ*x*u.2.1+x*D θ,θ) := by
  intro θ
  change ((1/x)*(σ*u.1+u.2.1),(Γ*x*u.2.1+x*D θ,θ))=_
  rw [one_div,mul_comm x⁻¹] <;> rfl

/-- This is one true invertible frame, not a rule for inspecting only
three tangent directions. The old physical dt and true d log depth
both read in it without a spare angular term. -/
theorem c30rTod5_the_density_clock_frame_is_bijective_and_its_actual_time_and_depth_have_the_literal_normalized_readings
    (Γ x σ:ℝ)(gp:0<Γ)(xp:0<x)(s2:σ^2=1)
    (D:E→L[ℝ]ℝ)(W:E) :
    let L:=c30rTod5ActualDensityClockGaussianFrame Γ x σ D W
    Function.Bijective L ∧
    ∀u:Z,let z:=L u;let r:=Γ*x
      σ*(z.1+D z.2.2/r-Γ*z.2.1/r^2)=u.1/x ∧
      D z.2.2/Γ-z.2.1/r= -u.2.1 := by
  intro L
  have sur:Function.Surjective L:=by
    intro z
    let b:ℝ:=(z.2.1-x*D z.2.2)/(Γ*x)
    let u:Z:=(σ*(x*z.1-b),b,z.2.2+(x*z.1) • W)
    have C:σ*u.1+u.2.1=x*z.1:=by
      change σ*(σ*(x*z.1-b))+b=_
      calc
        _=(σ^2)*(x*z.1-b)+b:=by ring
        _=_:=by rw [s2];ring
    refine ⟨u,?_⟩
    rw [show L u=_ from c30rTod5_the_actual_scaled_density_frame_reads_its_true_three_gaussian_columns Γ x σ D W u,C]
    change ((x*z.1)/x,Γ*x*b+x*D (z.2.2+(x*z.1) • W-(x*z.1) • W),
      z.2.2+(x*z.1) • W-(x*z.1) • W)=z
    rw [add_sub_cancel_right]
    refine Prod.ext (by field_simp [xp.ne']) (Prod.ext ?_ rfl)
    change Γ*x*b+x*D z.2.2=z.2.1
    dsimp only [b]
    field_simp [xp.ne',gp.ne'] <;> ring
  have inj:Function.Injective L:=by
    intro u v h
    let c (w:Z):ℝ:=σ*w.1+w.2.1
    let y (w:Z):E:=w.2.2-(c w) • W
    have ru:L u=(c u/x,Γ*x*u.2.1+x*D (y u),y u):=
      c30rTod5_the_actual_scaled_density_frame_reads_its_true_three_gaussian_columns Γ x σ D W u
    have rv:L v=(c v/x,Γ*x*v.2.1+x*D (y v),y v):=
      c30rTod5_the_actual_scaled_density_frame_reads_its_true_three_gaussian_columns Γ x σ D W v
    rw [ru,rv] at h
    have h1:c u/x=c v/x:=congrArg Prod.fst h
    have hc:c u=c v:=by
      calc
        c u=x*(c u/x):=by field_simp [xp.ne']
        _=x*(c v/x):=congrArg (fun z:ℝ=>x*z) h1
        _=c v:=by field_simp [xp.ne']
    have hy:y u=y v:=congrArg (fun z:Z=>z.2.2) h
    have hr:Γ*x*u.2.1+x*D (y u)=Γ*x*v.2.1+x*D (y v):=congrArg (fun z:Z=>z.2.1) h
    rw [hy] at hr
    have hb:u.2.1=v.2.1:=mul_left_cancel₀ (mul_ne_zero gp.ne' xp.ne') (add_right_cancel hr)
    have σne:σ≠0:=by intro H; rw [H] at s2; norm_num at s2
    change σ*u.1+u.2.1=σ*v.1+v.2.1 at hc
    rw [hb] at hc
    have ht:u.1=v.1:=mul_left_cancel₀ σne (add_right_cancel hc)
    change u.2.2-(σ*u.1+u.2.1) • W=v.2.2-(σ*v.1+v.2.1) • W at hy
    rw [ht,hb] at hy
    have he:u.2.2=v.2.2:=by
      simpa only [sub_add_cancel] using congrArg (fun z:E=>z+(σ*v.1+v.2.1) • W) hy
    exact Prod.ext ht (Prod.ext hb he)
  refine ⟨⟨inj,sur⟩,?_⟩
  intro u z r
  let w:=u.2.2-(σ*u.1+u.2.1) • W
  have e:z=((σ*u.1+u.2.1)/x,Γ*x*u.2.1+x*D w,w):=
    c30rTod5_the_actual_scaled_density_frame_reads_its_true_three_gaussian_columns Γ x σ D W u
  rw [e]
  dsimp only [r,Prod.fst,Prod.snd]
  constructor
  · have base:(σ*u.1+u.2.1)/x+D w/(Γ*x)-Γ*(Γ*x*u.2.1+x*D w)/(Γ*x)^2=σ*u.1/x:=by
      field_simp [xp.ne',gp.ne'] <;> ring
    rw [base]
    calc
      _=σ^2*u.1/x:=by ring
      _=_:=by rw [s2,one_mul]
  · field_simp [xp.ne',gp.ne'] <;> ring

/-- The normalized old Gaussian limit on these columns is diagonal.
The shear is made in one actual frame at one positive x and uses
the native Γ and W of the original counted reference. -/
theorem c30rTod5_the_same_normalized_Gaussian_end_has_its_exact_diagonal_block_in_the_density_clock_frame
    (γ:E→L[ℝ]E→L[ℝ]ℝ)(h D:E→L[ℝ]ℝ)(Γ x σ f:ℝ)(W:E)
    (xp:0<x)(s2:σ^2=1)
    (sym:∀a b,γ a b=γ b a)(mix:∀a,γ W a=Γ*h a+D a)
    (balance:Γ^2*f= -Γ+γ W W)(u v:Z) :
    let L:=c30rTod5ActualDensityClockGaussianFrame Γ x σ D W
    actualNHOriginalGaussianGauge γ h f (Γ*x) (L u) (L v)=
      Γ*(-u.1*v.1+u.2.1*v.2.1)+γ u.2.2 v.2.2 := by
  intro L
  let a (w:Z):ℝ:=σ*w.1+w.2.1
  let θ (w:Z):E:=w.2.2-(a w) • W
  let F (w:Z):Z:=(a w/x,x*w.2.1,θ w)
  have read(w:Z):L w=((F w).1,Γ*(F w).2.1+x*D (F w).2.2,(F w).2.2):=by
    rw [show L w=_ from c30rTod5_the_actual_scaled_density_frame_reads_its_true_three_gaussian_columns Γ x σ D W w]
    change (a w/x,Γ*x*w.2.1+x*D (θ w),θ w)=(a w/x,Γ*(x*w.2.1)+x*D (θ w),θ w)
    rw [mul_assoc]
  rw [read u,read v,actualNH_original_Gaussian_reread_after_true_Gamma_radius γ h D Γ x f W sym mix balance]
  have clean(w:Z):(F w).2.2+(x*(F w).1) • W=w.2.2:=by
    change w.2.2-(a w) • W+(x*(a w/x)) • W=w.2.2
    rw [show x*(a w/x)=a w by field_simp [xp.ne'],sub_add_cancel]
  have normal:(F u).1*(F v).2.1+(F v).1*(F u).2.1-x^2*(F u).1*(F v).1=
      -u.1*v.1+u.2.1*v.2.1:=by
    calc
      _=a u*v.2.1+a v*u.2.1-a u*a v:=by
        dsimp only [F,Prod.fst,Prod.snd]
        field_simp [xp.ne'] <;> ring
      _=-(σ^2)*u.1*v.1+u.2.1*v.2.1:=by dsimp only [a];ring
      _=_:=by rw [s2];ring
  simp only [actualNHSameOneNormalizedModel,clean,normal]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_density_clock_frame_is_bijective_and_its_actual_time_and_depth_have_the_literal_normalized_readings
#print axioms EMClassification.Tod4.c30rTod5_the_same_normalized_Gaussian_end_has_its_exact_diagonal_block_in_the_density_clock_frame
