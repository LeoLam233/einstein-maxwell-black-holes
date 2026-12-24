import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set ContinuousLinearMap
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Schwarz on the actual orthogonal plane of a unit timelike vector.
Only positivity on its orthogonal plane is used; the ambient metric
is neither replaced by a positive metric nor estimated by a
different observer. -/
private theorem c30rTod5_native_orthogonal_product_is_bounded
    (B:E→L[ℝ]E→L[ℝ]ℝ) (S:∀ a b,B a b=B b a) (V w x:E)
    (positive:∀ y,B V y=0→y≠0→0<B y y)
    (W:B V w=0)(X:B V x=0)
    (A D:ℝ)(A₀:0≤A)(D₀:0≤D)(wa:B w w≤A^2)(xa:B x x≤D^2):
    |B w x|≤A*D := by
  by_cases z:x=0
  · subst x
    rw [map_zero,abs_zero]
    exact mul_nonneg A₀ D₀
  have Xp:0<B x x:=positive x X z
  have Wp:0≤B w w:=by
    by_cases h:w=0
    · subst w; simp
    · exact (positive w W h).le
  let a:=B x x
  let b:=B w x
  let q:=a • w+(-b) • x
  have p:B V q=0:=by
    simp only [q,map_add,map_smul,smul_eq_mul,W,X,mul_zero,add_zero]
  have nn:0≤B q q:=by
    by_cases h:q=0
    · rw [h];simp
    · exact (positive q p h).le
  have qeq:B q q=a*(a*B w w-b^2):=by
    simp only [q,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [S x w]
    dsimp only [a,b]
    ring
  have aP:0<a:=Xp
  have c:B w x^2≤B w w*B x x:=by
    rw [qeq] at nn
    have h:=nonneg_of_mul_nonneg_right nn aP
    dsimp only [a,b] at h
    linarith only [h]
  have p₂:B w w*B x x≤A^2*D^2:=mul_le_mul wa xa Xp.le (sq_nonneg A)
  have h2:|B w x|^2≤(A*D)^2:=by
    rw [sq_abs]
    exact (c.trans p₂).trans_eq (by ring)
  by_contra! he
  have v:=mul_pos (sub_pos.mpr he) (add_pos_of_pos_of_nonneg
    (lt_of_le_of_lt (mul_nonneg A₀ D₀) he) (mul_nonneg A₀ D₀))
  nlinarith only [v,h2]

/-- In the original normalized observer frame, the estimates
needed for a truly timelike vertical recut come from the same
physical graph angle. The upper bound on the vertical pairing
gives the positive graph pressure; its lower bound controls
the derivatives of the new graph. The temporal vector can be
the actual extremal `∂t - r W`, not the stationary generator. -/
theorem c30rTod5_the_actual_unit_observer_angle_bounds_its_own_timelike_vertical_pairing_and_all_true_spatial_slopes
    (B:E→L[ℝ]E→L[ℝ]ℝ)(S:∀ a b,B a b=B b a)
    (pos:∀ V:E,B V V<0→∀ w:E,B V w=0→w≠0→0<B w w)
    (V n K:E)(VN:B V V= -1)(nN:B n n= -1)
    (M g₀ d:ℝ)(g₀p:0<g₀)(d₀:0≤d)
    (angle:-B V n∈Icc 1 M)(Kp:g₀^2≤ -(B K K))(Kobs:|B V K|≤d):
    g₀≤|B n K| ∧ |B n K|≤2*M*d ∧
    ∀ (X:E)(C s:ℝ), 0≤C→B V X=0→B X X≤C^2→B n (s • K+X)=0→
      |s|≤M*C/g₀ :=by
  have Mt:1≤M:=angle.1.trans angle.2
  have M₀:0≤M:=zero_le_one.trans Mt
  have Vt:B V V<0:=by rw [VN];norm_num
  have nt:B n n<0:=by rw [nN];norm_num
  let q (u:E):=u+(B V u) • V
  have qo(u:E):B V (q u)=0:=by
    simp only [q,map_add,map_smul,smul_eq_mul,VN]
    ring
  have qi(u v:E):B (q u) (q v)=B u v+(B V u)*(B V v):=by
    simp only [q,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [S u V,VN]
    ring
  have tnorm(w z:E)(wN:B w w= -1)(wt:B w w<0):
      B z z+(B w z)^2≥0:=by
    let t:=z+(B w z) • w
    have h:B w t=0:=by
      simp only [t,map_add,map_smul,smul_eq_mul,wN]
      ring
    have r:B t t=B z z+(B w z)^2:=by
      simp only [t,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      rw [S z w,wN];ring
    rw [←r]
    by_cases zt:t=0
    · rw [zt];simp
    · exact (pos w wt t h zt).le
  have low:g₀≤|B n K|:=by
    have p:=tnorm n K nN nt
    by_contra! bad
    have q:=mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg g₀p (abs_nonneg (B n K)))
    have eq:|B n K|^2=(B n K)^2:=sq_abs _
    nlinarith only [q,p,Kp,eq]
  have nSize:|B V n|≤M:=by rw [abs_of_nonpos (by linarith only [angle.1])];exact angle.2
  have nsq:(B V n)^2≤M^2:=by
    rw [←sq_abs]
    simpa only [pow_two] using mul_le_mul nSize nSize (abs_nonneg _) M₀
  have ksq:(B V K)^2≤d^2:=by
    rw [←sq_abs]
    simpa only [pow_two] using mul_le_mul Kobs Kobs (abs_nonneg _) d₀
  have nSize2:B (q n) (q n)≤M^2:=by rw [qi,nN];nlinarith only [nsq]
  have KSize2:B (q K) (q K)≤d^2:=by rw [qi];nlinarith only [ksq,Kp,sq_nonneg g₀]
  have bound:=c30rTod5_native_orthogonal_product_is_bounded B S V (q n) (q K) (pos V Vt)
    (qo n) (qo K) M d M₀ d₀ nSize2 KSize2
  have bndVk:|B V n*B V K|≤M*d:=by rw [abs_mul];exact mul_le_mul nSize Kobs (abs_nonneg _) M₀
  have high:|B n K|≤2*M*d:=calc
    _=|B (q n) (q K)-(B V n)*(B V K)|:=by rw [qi,add_sub_cancel_right]
    _≤|B (q n) (q K)|+|B V n*B V K|:=by
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using (abs_add_le (B (q n) (q K)) (-(B V n*B V K)))
    _≤M*d+M*d:=add_le_add bound bndVk
    _=2*M*d:=by ring
  refine ⟨low,high,?_⟩
  intro X C s C₀ Xv Cx tan
  have qX:q X=X:=by simp [q,Xv]
  have bx:=c30rTod5_native_orthogonal_product_is_bounded B S V (q n) X (pos V Vt)
    (qo n) Xv M C M₀ C₀ nSize2 Cx
  rw [←qX,qi,Xv,mul_zero,add_zero] at bx
  have t:B n X= -(s*B n K):=by
    simp only [map_add,map_smul,smul_eq_mul] at tan
    linarith only [tan]
  rw [t,abs_neg,abs_mul] at bx
  exact (le_div_iff₀ g₀p).2 ((mul_le_mul_of_nonneg_left low (abs_nonneg s)).trans bx)

/-- The pressure of the identical graph is the inverse square
of its unit normal's vertical pairing. An upper observer angle
therefore gives an actual uniform pressure margin, not only
the absence of an exactly null tangent. -/
theorem c30rTod5_the_actual_upper_vertical_pairing_pays_a_uniform_positive_pressure_of_the_same_spacelike_recut
    (q p C:ℝ)(p₀:0<p)(C₀:0<C)(bound:|q|≤C)(same:p*q^2=1):
    1/C^2≤p :=by
  have d:q^2≤C^2:=by
    rw [←sq_abs]
    simpa only [pow_two] using mul_le_mul bound bound (abs_nonneg _) C₀.le
  have e:=mul_le_mul_of_nonneg_left d p₀.le
  rw [same] at e
  exact (div_le_iff₀ (sq_pos_of_pos C₀)).2 (by simpa only [mul_comm] using e)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_unit_observer_angle_bounds_its_own_timelike_vertical_pairing_and_all_true_spatial_slopes
#print axioms EMClassification.Tod4.c30rTod5_the_actual_upper_vertical_pairing_pays_a_uniform_positive_pressure_of_the_same_spacelike_recut
