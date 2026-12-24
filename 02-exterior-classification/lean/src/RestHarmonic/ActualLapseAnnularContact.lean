import integration_tod3.RestActualLapseRadialBarrierOperator
import integration_tod3.RestActualLapseOperatorLinear

/-! Actual Hopf contact exclusion for the original lapse.
The annulus lies in the physical coordinate chart, the positive
barrier operator is the previously verified same operator, and
the final inward line has a positive genuine derivative. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_positive_derivative_germ_not_right_maximum
    (f : ℝ→ℝ) (F : ContDiffAt ℝ ∞ f 0) (hp : 0<deriv f 0)
    (R : ∀ᶠ t in 𝓝 (0:ℝ),0<t→ f t≤f 0) : False := by
  have D : ContinuousAt (deriv f) 0 :=
    ((F.fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ=>(1:ℝ)) 0)).continuousAt
  have G := (F.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp)
  have E : ∀ᶠ t in 𝓝 (0:ℝ),ContinuousAt f t ∧ 0<deriv f t ∧ (0<t→f t≤f 0) := by
    filter_upwards [G,D.eventually (Ioi_mem_nhds hp),R] with t h hD hR
    exact ⟨h.continuousAt,hD,hR⟩
  obtain ⟨r,r0,hr⟩ := Metric.mem_nhds_iff.mp E
  let q := r/2
  have q0 : 0<q := half_pos r0
  have h (t : ℝ) (ht : t∈Icc 0 q) :
      ContinuousAt f t ∧ 0<deriv f t ∧ (0<t→f t≤f 0) := by
    apply hr
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self r0)
  have M := strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) q)
    (fun t ht=>(h t ht).1.continuousWithinAt)
    (fun t ht=>(h t (interior_subset ht)).2.1)
  have a : (0:ℝ)∈Icc 0 q := ⟨le_rfl,q0.le⟩
  have b : q∈Icc 0 q := ⟨q0.le,le_rfl⟩
  exact not_lt_of_ge ((h q b).2.2 q0) (M a b q0)

def restMassLapseAnnulus (y : SpaceModel) (R : ℝ) : Set SpaceModel :=
  {z | R/2≤‖z-y‖ ∧ ‖z-y‖≤R}

theorem rest_mass_actual_lapse_positive_annular_contact_excluded
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : SpaceModel→Ix3→ℝ)
    (u : SpaceModel→ℝ) (y x : SpaceModel) (R a κ B c δ : ℝ)
    (R0 : 0<R) (a0 : 0<a) (κ0 : 0<κ) (δ0 : 0<δ)
    (apart : ‖x-y‖=R) (hmax : IsLocalMax u x) (touch : u x=c)
    (Uc : ∀ z∈restMassLapseAnnulus y R,ContDiffAt ℝ ∞ u z)
    (sub : ∀ z∈restMassLapseAnnulus y R,0≤restMassLapseWrittenOperator A b u z)
    (AS : ∀ z∈restMassLapseAnnulus y R,∀ i j,A z i j=A z j i)
    (AP : ∀ z∈restMassLapseAnnulus y R,∀ v : Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (A z) v)
    (price : B<2*a*κ*(R/2)^2)
    (lower : ∀ z∈restMassLapseAnnulus y R,κ*‖z-y‖^2≤
      spinPhysicalQuadratic (A z) (fun i=>z i-y i))
    (upper : ∀ z∈restMassLapseAnnulus y R,
      (∑ i : Ix3,A z i i)+(∑ i : Ix3,b z i*(z i-y i))≤B)
    (out : ∀ z,‖z-y‖=R→u z≤c)
    (inside : ∀ z,‖z-y‖=R/2→u z≤c-δ) : False := by
  let K := restMassLapseAnnulus y R
  let φ := restMassLapseAnnularBarrier y a R
  let f := fun z=>u z+δ*φ z
  have C : ContDiff ℝ ∞ φ := rest_mass_actual_annular_barrier_smooth y a R
  have fc (z : SpaceModel) (hz : z∈K) : ContDiffAt ℝ ∞ f z :=
    (Uc z hz).add (contDiffAt_const.mul C.contDiffAt)
  have Bound (z : SpaceModel) (hz : z∈K) : f z≤c := by
    by_contra no
    have KC : IsCompact K := by
      have K_eq : K=Metric.closedBall y R∩(Metric.ball y (R/2))ᶜ := by
        ext w
        change (R/2≤‖w-y‖ ∧ ‖w-y‖≤R) ↔ (dist w y≤R ∧ ¬dist w y<R/2)
        rw [dist_eq_norm,not_lt]
        exact and_comm
      rw [K_eq]
      exact (isCompact_closedBall y R).inter_right Metric.isOpen_ball.isClosed_compl
    obtain ⟨t,ht,tM⟩ := KC.exists_isMaxOn (f:=f) ⟨z,hz⟩ (fun w hw=>(fc w hw).continuousAt.continuousWithinAt)
    have Fp : c<f t := (lt_of_not_ge no).trans_le (tM hz)
    have tK : R/2≤‖t-y‖ ∧ ‖t-y‖≤R := ht
    have noO : ‖t-y‖≠R := by
      intro eq
      have V : φ t=0 := by
        unfold φ restMassLapseAnnularBarrier
        rw [rest_mass_lapse_barrier_radius_is_actual_distance_sq,eq,sub_self]
      change c<u t+δ*φ t at Fp
      rw [V,mul_zero,add_zero] at Fp
      exact (not_lt_of_ge (out t eq)) Fp
    have noI : ‖t-y‖≠R/2 := by
      intro eq
      have V : φ t≤1 := by
        unfold φ restMassLapseAnnularBarrier
        have Z : Real.exp (-a*restMassLapseBarrierRadiusSquared y t)≤1 := by
          rw [Real.exp_le_one_iff]
          rw [rest_mass_lapse_barrier_radius_is_actual_distance_sq]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a0.le) (sq_nonneg _)
        linarith only [Z,Real.exp_pos (-a*R^2)]
      have E := mul_le_mul_of_nonneg_left V δ0.le
      change c<u t+δ*φ t at Fp
      linarith only [Fp,E,inside t eq]
    have Ko : {w : SpaceModel | R/2<‖w-y‖ ∧ ‖w-y‖<R}∈𝓝 t := by
      have o : IsOpen {w : SpaceModel | R/2<‖w-y‖ ∧ ‖w-y‖<R} :=
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
          (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
      exact o.mem_nhds ⟨lt_of_le_of_ne tK.1 (Ne.symm noI),lt_of_le_of_ne tK.2 noO⟩
    have localM : IsLocalMax f t := by
      change ∀ᶠ w in 𝓝 t,f w≤f t
      have Ko' : ∀ᶠ w in 𝓝 t,R/2<‖w-y‖ ∧ ‖w-y‖<R := Ko
      exact Ko'.mono (fun w hw=>tM (show w∈K from ⟨hw.1.le,hw.2.le⟩))
    have f0 := rest_mass_actual_written_elliptic_operator_nonpositive_at_local_max A b f t (fc t ht)
      localM (AS t ht) (AP t ht)
    have δL : 0<restMassLapseWrittenOperator A b φ t :=
      rest_mass_lapse_actual_radial_barrier_annulus_operator_positive A b y t a R κ B
        a0 R0 κ0 tK.1 price (lower t ht) (upper t ht)
    change restMassLapseWrittenOperator A b (fun z=>u z+δ*φ z) t≤0 at f0
    rw [rest_mass_lapse_actual_written_operator_add_const_mul A b u φ δ t (Uc t ht) C.contDiffAt] at f0
    exact (not_lt_of_ge f0) (add_pos_of_nonneg_of_pos (sub t ht) (mul_pos δ0 δL))
  let l := fun s : ℝ=>x+s • (y-x)
  have l0 : l 0=x := by simp [l]
  have X : x∈K := by change R/2≤‖x-y‖ ∧ ‖x-y‖≤R; rw [apart]; exact ⟨(half_lt_self R0).le,le_rfl⟩
  have lD : HasDerivAt l (y-x) 0 := by
    simpa only [l,one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (y-x)).const_add x
  have lC : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have Fc : ContDiffAt ℝ ∞ f (l 0) := l0.symm ▸ fc x X
  have F := Fc.comp 0 lC.contDiffAt
  have D := ((fc x X).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 lD l0.symm
  have dp : 0<deriv (f ∘ l) 0 := by
    rw [D.deriv]
    change 0<fderiv ℝ (fun z=>u z+δ*φ z) x (y-x)
    have N := ((Uc x X).differentiableAt (by simp)).hasFDerivAt.add
      ((C.differentiable (by simp) x).hasFDerivAt.const_mul δ)
    have NN : fderiv ℝ (fun z=>u z+δ*φ z) x=fderiv ℝ u x+δ • fderiv ℝ φ x := N.fderiv
    rw [NN,hmax.fderiv_eq_zero]
    simp only [_root_.smul_apply,smul_eq_mul,zero_add]
    unfold φ
    rw [rest_mass_lapse_actual_radial_barrier_inward_direction,apart]
    positivity
  apply rest_mass_actual_positive_derivative_germ_not_right_maximum (f ∘ l) F dp
  have h0 : (f ∘ l) 0=c := by
    have V : φ x=0 := by
      unfold φ restMassLapseAnnularBarrier
      rw [rest_mass_lapse_barrier_radius_is_actual_distance_sq,apart,sub_self]
    change u (l 0)+δ*φ (l 0)=c
    rw [l0,touch,V,mul_zero,add_zero]
  filter_upwards [Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)] with s hs hs0
  have I : l s-y=(1-s) • (x-y) := by
    unfold l
    rw [sub_smul,one_smul,smul_sub,smul_sub]
    abel
  have sH : s<1/2 := hs
  have r : ‖l s-y‖=(1-s)*R := by rw [I,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),apart]
  have T : l s∈K := by
    change R/2≤‖l s-y‖ ∧ ‖l s-y‖≤R
    rw [r]
    constructor
    · nlinarith only [mul_pos R0 (sub_pos.mpr sH)]
    · nlinarith only [mul_pos R0 hs0]
  rw [h0]
  exact Bound (l s) T

#print axioms rest_mass_actual_positive_derivative_germ_not_right_maximum
#print axioms rest_mass_actual_lapse_positive_annular_contact_excluded
end
end EMClassification.Tod3.RestHarmonic
