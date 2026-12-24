import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_METRIC_AND_FARADAY

/-! A true signed observer curve can move through the entire root
while remaining in the original open radial band for every auxiliary
parameter. Its derivative is the required raw radial component. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped ContDiff
noncomputable section
set_option autoImplicit false

def knActualSignedObserverMargin (lo hi r:ℝ) : ℝ :=
  (r-lo)*(hi-r)/(hi-lo)

def knActualSignedObserverRadius (lo hi ε r t:ℝ) : ℝ :=
  let δ:=knActualSignedObserverMargin lo hi r
  r-ε*t*δ^2/(δ^2+t^2)

theorem kn_actual_signed_observer_margin_is_strict_and_below_both_walls
    (lo hi r:ℝ) (R:r∈Ioo lo hi) :
    let δ:=knActualSignedObserverMargin lo hi r
    0<δ ∧ δ≤r-lo ∧ δ≤hi-r := by
  intro δ
  have L : 0<r-lo:=sub_pos.mpr R.1
  have H : 0<hi-r:=sub_pos.mpr R.2
  have D : 0<hi-lo:=sub_pos.mpr (R.1.trans R.2)
  refine ⟨div_pos (mul_pos L H) D,(div_le_iff₀ D).mpr ?_,(div_le_iff₀ D).mpr ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith only [L]) L.le
  · rw [mul_comm (r-lo)]
    exact mul_le_mul_of_nonneg_left (by linarith only [H]) H.le

theorem kn_actual_signed_observer_radius_remains_in_exact_original_open_band
    (lo hi ε r t:ℝ) (R:r∈Ioo lo hi) (ε2:ε^2=1) :
    knActualSignedObserverRadius lo hi ε r t∈Ioo lo hi := by
  let δ:=knActualSignedObserverMargin lo hi r
  obtain ⟨d,L,H⟩:=kn_actual_signed_observer_margin_is_strict_and_below_both_walls lo hi r R
  change 0<δ at d
  change δ≤r-lo at L
  change δ≤hi-r at H
  have C : (δ^2+t^2)>0 := by positivity
  have q : |ε|=1 := by
    have s : |ε|^2=1 := by rwa [sq_abs]
    nlinarith only [s,abs_nonneg ε]
  have B : |ε*t*δ^2/(δ^2+t^2)|≤δ/2 := by
    rw [abs_div,abs_of_pos C,abs_mul,abs_mul,q,one_mul,abs_of_nonneg (sq_nonneg δ)]
    apply (div_le_iff₀ C).2
    have Q : 2*|t| * δ ≤ δ^2+t^2 := by nlinarith only [sq_nonneg (|t|-δ),sq_abs t]
    nlinarith only [mul_le_mul_of_nonneg_right Q d.le]
  have rL := (abs_le.mp B).1
  have rH := (abs_le.mp B).2
  change r-ε*t*δ^2/(δ^2+t^2)∈Ioo lo hi
  exact ⟨by linarith only [d,L,rH],by linarith only [d,H,rL]⟩

theorem kn_actual_signed_observer_radius_has_the_same_true_radial_derivative
    (lo hi ε r:ℝ) (R:r∈Ioo lo hi) :
    knActualSignedObserverRadius lo hi ε r 0=r ∧
    HasDerivAt (knActualSignedObserverRadius lo hi ε r) (-ε) 0 := by
  let δ:=knActualSignedObserverMargin lo hi r
  have δ0:0<δ:=(kn_actual_signed_observer_margin_is_strict_and_below_both_walls lo hi r R).1
  have d2:δ^2≠0:=pow_ne_zero _ δ0.ne'
  refine ⟨by simp [knActualSignedObserverRadius],?_⟩
  have N : HasDerivAt (fun t:ℝ=>ε*t*δ^2) (ε*δ^2) 0 := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id (0:ℝ)).const_mul ε).mul_const (δ^2))
  have D : HasDerivAt (fun t:ℝ=>δ^2+t^2) 0 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).pow 2).const_add (δ^2))
  have D0 : ((fun t:ℝ=>δ^2+t^2) 0)≠0 := by simpa using d2
  have H := ((N.div D D0).const_sub r)
  change HasDerivAt (fun t:ℝ=>r-ε*t*δ^2/(δ^2+t^2)) _ 0 at H
  apply H.congr_deriv
  simp only [mul_zero,sub_zero]
  field_simp [d2,δ0.ne']
  simp

theorem kn_actual_signed_observer_radius_is_jointly_smooth_inside_original_band
    (lo hi ε r t:ℝ) (R:r∈Ioo lo hi) :
    ContDiffAt ℝ ∞ (fun x:ℝ×ℝ=>knActualSignedObserverRadius lo hi ε x.1 x.2) (r,t) := by
  have M : ContDiff ℝ ∞ (knActualSignedObserverMargin lo hi) := by
    unfold knActualSignedObserverMargin
    fun_prop
  have d : 0<knActualSignedObserverMargin lo hi r:=
    (kn_actual_signed_observer_margin_is_strict_and_below_both_walls lo hi r R).1
  have C : ContDiffAt ℝ ∞ (fun x:ℝ×ℝ=>knActualSignedObserverMargin lo hi x.1) (r,t) :=
    M.contDiffAt.comp _ contDiffAt_fst
  have NZ : (knActualSignedObserverMargin lo hi r)^2+t^2≠0 := ne_of_gt (by positivity)
  let δ:=fun x:ℝ×ℝ=>knActualSignedObserverMargin lo hi x.1
  change ContDiffAt ℝ ∞ (fun x:ℝ×ℝ=>x.1-ε*x.2*(δ x)^2/((δ x)^2+x.2^2)) (r,t)
  have E : ContDiffAt ℝ ∞ (fun _:ℝ×ℝ=>ε) (r,t) :=contDiffAt_const
  exact contDiffAt_fst.sub ((((E.mul contDiffAt_snd).mul (C.pow 2)).div
    ((C.pow 2).add (contDiffAt_snd.pow 2)) NZ))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_observer_margin_is_strict_and_below_both_walls
#print axioms EMClassification.KNConverse.kn_actual_signed_observer_radius_remains_in_exact_original_open_band
#print axioms EMClassification.KNConverse.kn_actual_signed_observer_radius_has_the_same_true_radial_derivative
#print axioms EMClassification.KNConverse.kn_actual_signed_observer_radius_is_jointly_smooth_inside_original_band
